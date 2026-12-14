// Copyright (C) 2026 Masaya Taniguchi
// SPDX-License-Identifier: GPL-3.0-or-later

package isabelle.typst

import isabelle._
import isabelle.Document_Build.{Context, Directory, Document_Output, Document_Variant}

class Engine extends Document_Build.Engine("typst") {
  override def prepare_directory(
    context: Context, dir: Path, doc: Document_Variant, verbose: Boolean
  ): Directory = {
    val out = context.make_directory(dir, doc)
    val info = context.session_context.sessions_structure(context.session)
    val home = Path.explode("$ISABELLE_TYPST_HOME")
    val templates = home + Path.basic("templates")
    val files = info.document_files
    // The editable export contains project sources. Keep the paper's own LICENSE separate.
    val license = Path.basic("Isabelle-Typst-LICENSE.txt")
    if (files.exists(_._2 == license))
      error("Reserved Isabelle/Typst document file: " + license.implode)
    Isabelle_System.copy_file(home + Path.basic("LICENSE"), out + license)
    for (file <- List("root.typ", "isabelle.typ", "isabelle.sublime-syntax", "style.css").map(Path.basic)
         if !files.exists(_._2 == file))
      Isabelle_System.copy_file_base(templates, file, out)
    for ((base, file) <- files)
      Isabelle_System.copy_file_base(info.dir + base, file, out)

    // Fragments are complete Typst source and one JSON record per line.
    def fragments(file: String): List[String] =
      context.session_document_theories.flatMap(t =>
        context.session_context.get(t.theory, "typst/" + file).map(_.text))

    val bodies = fragments("body.typ")
    if (bodies.isEmpty) error("No Typst material in " + context.session)
    File.write(out + Path.basic("body.typ"),
      bodies.mkString("#import \"isabelle.typ\": *\n", "", ""))
    File.write(out + Path.basic("isabelle.json"),
      fragments("records.jsonl").iterator.flatMap(_.linesIterator).mkString("[", ",\n", "]"))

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
    compile(context, directory, "index.html", verbose)
    val css = File.read(out + Path.basic("style.css"))
    File.write(html, File.read(html).replace("</head>", "<style>" + css + "</style></head>").nn)
    directory
  }

  private def compile(context: Context, d: Directory, file: String,
    verbose: Boolean): List[String] = {
    val cmd = "typst compile --root . --features html " + d.root_name_script("typ") + " " + Bash.string(file)
    val result = context.progress.bash(cmd, cwd = d.doc_dir, echo = verbose)
    val log = result.out_lines ::: result.err_lines
    if (!result.ok) throw new Document_Build.Build_Error(log, List("Typst: " + result.err))
    log
  }

  override def build_document(
    context: Context, directory: Directory, verbose: Boolean
  ): Document_Output = {
    val log = compile(context, directory, directory.root_name + ".pdf", verbose)
    directory.make_document(log, Nil)
  }
}
