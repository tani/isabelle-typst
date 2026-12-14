package isabelle.typst

import isabelle._
import isabelle.Document_Build.{Context, Directory, Document_Output, Document_Variant}
import scala.collection.mutable.ListBuffer

/** Keep the presentation tree. PIDE typing payloads are annotations, not printed text. */
private object Presentation {
  def tree(t: XML.Tree): JSON.T = t match {
    case XML.Text(s) => Symbol.decode(s)
    case XML.Wrapped_Elem(_, _, visible) => node("group", Nil, visible)
    case XML.Elem(Markup(k, props), body) => node(k, props, body)
  }

  def node(k: String, props: Properties.T, body: XML.Body): JSON.T = {
    val attrs = props.collect {
      case (key, value) if Set("name", "kind", "width", "indent").contains(key) =>
        key -> Symbol.decode(value)
    }
    JSON.Object("tag" -> k, "attrs" -> attrs.toMap, "children" -> body.map(tree))
  }

  case class Record(kind: String, ref: String, theory: String, line: String, body: XML.Body) {
    def location: String = theory + ":" + line
    def json: JSON.T = JSON.Object(
      "kind" -> kind, "ref" -> ref, "theory" -> theory, "line" -> line,
      "value" -> Symbol.decode(XML.content(body)), "tree" -> body.map(tree))
  }

  def write(context: Context, out: Path): Unit = {
    val session = context.session_context
    val prefix = "typst/block/"
    val entries = session.entry_names().filter(_.name.startsWith(prefix)).groupBy(_.theory)
    val source = new StringBuilder("#import \"isabelle.typ\": *\n")
    val records = ListBuffer.empty[Record]
    for {
      theory <- context.session_document_theories.map(_.theory)
      entry <- entries.getOrElse(theory, Nil).sortBy(_.name.stripPrefix(prefix).toInt)
      case XML.Elem(Markup("span", meta), nodes) <- session(theory, entry.name).yxml()
    } {
      val line = Properties.get(meta, "line").getOrElse("0")
      source.append("// " + theory + ":" + line + "\n")
      nodes.foreach {
        case XML.Text(s) => source.append(Symbol.decode(s))
        case XML.Elem(Markup(kind, props), content) =>
          val ref = Properties.get(props, "ref").map(Symbol.decode).getOrElse("")
          source.append("#isa(" + records.length + ")")
          records += Record(kind, ref, theory, line, content)
      }
      source.append("\n\n")
    }
    if (entries.isEmpty) error("No Typst material in " + context.session)
    val facts = records.filter(_.kind == "theorem").groupBy(_.ref)
    for ((key, defs) <- facts if defs.size > 1)
      error("Duplicate theorem label " + quote(key) + " at " + defs.map(_.location).mkString(", "))
    for (r <- records if r.kind == "ref" && !facts.contains(r.ref))
      error("Unresolved theorem reference " + quote(r.ref) + " at " + r.location)
    File.write(out + Path.basic("body.typ"), source.toString)
    File.write(out + Path.basic("isabelle.json"), JSON.Format(records.toList.map(_.json)))
  }
}

class Engine extends Document_Build.Engine("typst") {
  override def prepare_directory(
    context: Context, dir: Path, doc: Document_Variant, verbose: Boolean
  ): Directory = {
    val out = context.make_directory(dir, doc)
    val info = context.session_context.sessions_structure(context.session)
    val templates = Path.explode("$ISABELLE_TYPST_HOME/templates")
    val files = info.document_files
    for (file <- List("root.typ", "isabelle.typ", "style.css").map(Path.basic)
         if !files.exists(_._2 == file))
      Isabelle_System.copy_file_base(templates, file, out)
    for ((base, file) <- files)
      Isabelle_System.copy_file_base(info.dir + base, file, out)
    Presentation.write(context, out)
    val version = context.progress.bash("typst --version").check.out
    val selected = "root_" + doc.name
    val root = if ((out + Path.basic(selected + ".typ")).is_file) selected else "root"
    val meta = Shasum.make_meta_info(SHA1.digest(name + doc.print + version + root))
    val inputs = Shasum.make_sorted(
      File.find_files(out, follow_links = true, relative = true)
        .map(p => SHA1.digest(out + p) -> p.implode))
    val directory = Directory(out, doc, root, meta ::: inputs)
    // Isabelle exports this directory before building a PDF in a private temporary tree.
    val html = out + Path.basic("index.html")
    compile(context, directory, "--features html ", "index.html", verbose)
    val css = File.read(out + Path.basic("style.css"))
    File.write(html, File.read(html).replace("</head>", "<style>" + css + "</style></head>").nn)
    directory
  }

  private def compile(context: Context, d: Directory, flags: String, file: String,
    verbose: Boolean): List[String] = {
    val cmd = "typst compile --root . " + flags + d.root_name_script("typ") + " " + Bash.string(file)
    val result = context.progress.bash(cmd, cwd = d.doc_dir, echo = verbose)
    val log = result.out_lines ::: result.err_lines
    if (!result.ok) throw new Document_Build.Build_Error(log, List("Typst: " + result.err))
    log
  }

  override def build_document(
    context: Context, directory: Directory, verbose: Boolean
  ): Document_Output = {
    val log = compile(context, directory, "--features html ", directory.root_name + ".pdf", verbose)
    directory.make_document(log, Nil)
  }
}
