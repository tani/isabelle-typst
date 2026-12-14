// Copyright (C) 2026 Masaya Taniguchi
// SPDX-License-Identifier: 0BSD

import com.lowagie.text.pdf.*
import isabelle.JSON
import java.nio.ByteBuffer
import java.nio.charset.StandardCharsets.{UTF_8, UTF_16BE}
import java.nio.file.{Files, Path}
import java.security.MessageDigest
import java.util.HexFormat
import org.jsoup.Jsoup
import scala.jdk.CollectionConverters.*
import scala.language.unsafeNulls
import scala.util.Using

/** Read Typst's page streams directly. Bookmarks and metadata are not page text. */
object TypstPDF {
  private def bytes(stream: PdfStream): Array[Byte] =
    PdfReader.getStreamBytes(stream.asInstanceOf[PRStream])

  private def cmap(font: PdfDictionary): Map[Int, String] = {
    require(font.getAsName(PdfName.ENCODING) == new PdfName("Identity-H"))
    val data = new String(bytes(font.getAsStream(PdfName.TOUNICODE)), UTF_8)
    require(!data.contains("beginbfrange"), "Expected bfchar mappings")
    val entries = """<([0-9a-fA-F]{4})>\s*<([0-9a-fA-F]+)>""".r
    (for {
      block <- "(?s)beginbfchar(.*?)endbfchar".r.findAllMatchIn(data)
      pair <- entries.findAllMatchIn(block.group(1))
    } yield Integer.parseInt(pair.group(1), 16) ->
      new String(HexFormat.of().parseHex(pair.group(2)), UTF_16BE)).toMap
  }

  private def pageText(reader: PdfReader, page: Int): String = {
    val fonts = reader.getPageN(page).getAsDict(PdfName.RESOURCES).getAsDict(PdfName.FONT)
    val maps: Map[PdfName, Map[Int, String]] = fonts.getKeys.asScala.collect { case name: PdfName =>
      name -> cmap(fonts.getAsDict(name))
    }.toMap
    val parser = new PdfContentParser(new PRTokeniser(reader.getPageContent(page)))
    val text = new StringBuilder
    var font = Map.empty[Int, String]
    def show(s: PdfString): Unit = {
      val codes = ByteBuffer.wrap(s.getBytes)
      while (codes.hasRemaining) text.append(font(codes.getShort() & 0xffff))
    }
    // Each text object in this fixture selects a font. TJ numbers adjust spacing.
    var op = parser.parse(null)
    while (!op.isEmpty) {
      op.get(op.size - 1).toString match {
        case "BT" => font = Map.empty
        case "Tf" => font = maps(op.get(0).asInstanceOf[PdfName])
        case "Tj" => show(op.get(0).asInstanceOf[PdfString])
        case "TJ" =>
          val items = op.get(0).asInstanceOf[PdfArray]
          for (i <- 0 until items.size) Option(items.getAsString(i)).foreach(show)
        case _ =>
      }
      op = parser.parse(op)
    }
    text.result()
  }

  private def checkAssets(reader: PdfReader, files: Map[String, Array[Byte]]): Unit = {
    val names = reader.getCatalog.getAsDict(PdfName.NAMES).getAsDict(PdfName.EMBEDDEDFILES)
    val entries = PdfNameTree.readTree(names)
    require(entries.size == files.size, "Unexpected number of PDF attachments")
    for ((name, expected) <- files) {
      require(entries.containsKey(name), s"Missing PDF attachment: $name")
      val ref = entries.get(name).asInstanceOf[PdfObject]
      val spec = PdfReader.getPdfObject(ref).asInstanceOf[PdfDictionary]
      val file = spec.getAsDict(PdfName.EF).getAsStream(PdfName.F)
      require(file.getAsName(PdfName.TYPE) == PdfName.EMBEDDEDFILE)
      require(bytes(file).sameElements(expected), s"Incorrect PDF attachment: $name")
    }

    val reviewed = Set("LibertinusSerif-Regular", "LibertinusSerif-Italic",
      "LibertinusSerif-Bold", "NewCMMath-Book", "DejaVuSansMono", "DejaVuSansMono-Bold")
    val srgb = "c56e1685d888f5edb92fe07f2750f387f8fe8e91b32ff8fb0b56bfbbb9458353"
    val objects = (1 until reader.getXrefSize).map(i => reader.getPdfObject(i))
    val faces = objects.collect {
      case d: PdfDictionary if d.getAsName(PdfName.TYPE) == PdfName.FONT =>
        d.getAsName(PdfName.BASEFONT).toString.drop(1)
          .replaceFirst("^[A-Z]{6}\\+", "").stripSuffix("-Identity-H")
    }.toSet
    require(faces.nonEmpty && faces.subsetOf(reviewed), "Review font licenses: " + (faces -- reviewed))
    val profiles = objects.collect {
      case a: PdfArray if a.size > 0 && a.getAsName(0) == PdfName.ICCBASED =>
        HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes(a.getAsStream(1))))
    }
    require(profiles.toSet == Set(srgb), "Review ICC profile license")
  }

  def text(pdf: Array[Byte], files: Map[String, Array[Byte]] = Map.empty): String = {
    val reader = new PdfReader(pdf)
    try {
      require(!reader.isRebuilt && reader.getNumberOfPages > 0, "Invalid PDF cross-reference table or pages")
      if (files.nonEmpty) checkAssets(reader, files)
      (1 to reader.getNumberOfPages).map(pageText(reader, _)).mkString("\n")
    }
    finally reader.close()
  }
}

object Check {
  private def read(path: Path): String = Files.readString(path)
  private def records(out: Path): List[JSON.Object.T] =
    JSON.Value.List.unapply(JSON.parse(read(out.resolve("isabelle.json"))), JSON.Object.unapply).get

  private def checkPaper(out: Path): Unit = {
    val data = records(out)
    val facts = data.filter(_("kind") == "theorem").map(_("ref"))
    require(facts == List("twice", "cancel"))
    require(data.exists(x => x("kind") == "thm" && x("ref") == "palindrome"))
    require(!data.exists(_("ref") == "qed"))
    val tags = JSON.Format(data)
    for (name <- List("notation", "block")) require(tags.contains("\"" + name + "\""))

    val license = read(Path.of("LICENSE"))
    val notices = read(Path.of("THIRD_PARTY_NOTICES.txt"))
    require(license.startsWith("BSD Zero Clause License\n"))
    require(license.replaceAll("\\s+", " ").contains("for any purpose with or without fee is hereby granted."))
    for (term <- List("SIL OPEN FONT LICENSE", "GUST Font License", "LPPL Version 1.3c",
         "Bitstream Vera Fonts Copyright", "Arev Fonts Copyright", "CC0 1.0 Universal",
         "ISABELLE COPYRIGHT NOTICE", "Apache License")) require(notices.contains(term), term)
    val files = Map("Isabelle-Typst-LICENSE.txt" -> license, "THIRD_PARTY_NOTICES.txt" -> notices)
    for ((name, content) <- files) require(read(out.resolve(name)) == content, name)
    val syntax = out.resolve("isabelle.sublime-syntax")
    require(Files.mismatch(syntax, Path.of("templates/isabelle.sublime-syntax")) == -1)
    require(read(syntax).contains("SPDX-License-Identifier: 0BSD"))

    val html = read(out.resolve("index.html"))
    val doc = Jsoup.parse(html)
    val embedded = doc.select("details").asScala.map { section =>
      section.selectFirst("summary").text -> section.selectFirst("pre").wholeText
    }.toMap
    require(embedded("Isabelle/Typst · 0BSD") == license && embedded("Third-party notices") == notices)
    val css = read(out.resolve("style.css"))
    require(html.contains(css) && !css.toLowerCase.contains("@import") && !css.toLowerCase.contains("url("))
    require(!html.toLowerCase.contains("@font-face"), "Review web font licenses")
    for (element <- doc.getAllElements.asScala if element.tagName != "a";
         key <- List("src", "href", "xlink:href", "poster", "srcset") if element.hasAttr(key)) {
      val url = element.attr(key)
      require(url.startsWith("#") || url.startsWith("data:"), s"Non-local asset: $url")
    }
    val ids = doc.select("[id]").asScala.map(_.id).toSet
    val refs = doc.select("a[href]").asScala.map(_.attr("href")).filter(_.startsWith("#")).map(_.tail).toSet
    require(refs.subsetOf(ids), "Unresolved links: " + (refs -- ids))
    require(refs("thm-1") && refs.count(_.startsWith("ix-")) == 3)
    for (selector <- List("svg", "style", ".command", ".inner", "[role=doc-bibliography]"))
      require(!doc.select(selector).isEmpty, selector)
    require(html.contains("function <span><svg") && html.contains("induction") && html.contains("simp_all"))
    val listing = doc.selectFirst("code[data-lang=isabelle]")
    require("color: #[a-f0-9]+".r.findAllIn(listing.html).toSet.size >= 3)
    require(listing.select("span").asScala.exists(_.text == "value"))
    println("Verified " + facts.size + " theorems and " + refs.size + " internal links")

    val documents = files.map((name, contents) => name -> contents.getBytes(UTF_8))
    val full = Files.readAllBytes(out.resolveSibling("document.pdf"))
    val short = compile(out, "", "--features", "html", "--input", "proofs=hide", "root.typ")
    for ((pdf, show) <- List((full, true), (short, false))) {
      val text = TypstPDF.text(pdf, documents).replaceAll("(?U)\\s+", " ")
      require(text.contains("simp_all") == show, s"Unexpected proof visibility: $text")
      for (expected <- List("Theorem 1 twice", "Theorem 2 cancel", "lemma twice", "Nipkow",
           "value \"rev [1, 2, 1 :: nat]\""))
        require(text.contains(expected), s"Missing from PDF: $expected")
    }
    val probe = compile(out, "#set document(title: \"MetadataOnly\")\nFirst page\n#pagebreak()\nSecond page", "-")
    require(TypstPDF.text(probe) == "First page\nSecond page")
    println("Verified 0BSD and third-party notices in the editable project, HTML and both PDFs")
  }

  private def compile(out: Path, input: String, args: String*): Array[Byte] = {
    val cmd = Seq("typst", "compile", "--format", "pdf") ++ args :+ "-"
    val process = new ProcessBuilder(cmd*).directory(out.toFile)
      .redirectError(ProcessBuilder.Redirect.INHERIT).start()
    Using.resource(process.getOutputStream)(_.write(input.getBytes(UTF_8)))
    val bytes = Using.resource(process.getInputStream)(_.readAllBytes())
    require(process.waitFor() == 0, cmd.mkString(" "))
    bytes
  }

  private def checkTheories(root: Path): Unit = {
    val out = root.resolve("output/document")
    require(read(out.resolve("LICENSE")) == "Author's own license")
    require(Files.mismatch(out.resolve("Isabelle-Typst-LICENSE.txt"), Path.of("LICENSE")) == -1)
    val data = records(out)
    val body = read(out.resolve("body.typ"))
    val html = read(out.resolve("index.html"))
    def fields(kind: String, key: String) = data.filter(_("kind") == kind).map(_(key))
    require(fields("theorem", "ref") == List("refl", "last_fact"))
    require(fields("section", "value") == List("First result", "Last result"))
    require(fields("prose", "value").mkString == "#panic(\"literal\") α 𝒜 ⟹ back\\slash\nSecond line.")
    require(!body.contains("panic") && html.contains("panic"))
    val positions = List("First result", "No data in this theory.", "Last result").map(html.indexOf(_))
    require(positions.head >= 0 && positions == positions.sorted)
    require(html.contains("href=\"#thm-2\"") && html.contains("href=\"#thm-1\""))

    // Compare the ML exports directly with the assembled document.
    val exports = Using.resource(Files.walk(root.resolve("exports")))(_.iterator.asScala.toList.sortBy(_.toString))
    val fragments = exports.filter(_.endsWith("records.jsonl"))
    require(fragments.size == 2 && fragments.flatMap(f => read(f).linesIterator.map(JSON.Object.parse)) == data)
    val sources = exports.filter(_.endsWith("body.typ"))
    require(sources.size == 3 && sources.forall(f => body.contains(read(f))))
    println("Verified theory order, global references, symbols and literal prose")
  }

  def main(args: Array[String]): Unit = {
    require(args.length == 1 || args.length == 2, "Expected paper directory and optional multi-theory fixture")
    checkPaper(Path.of(args(0)).resolve("output/document"))
    if (args.length == 2) checkTheories(Path.of(args(1)))
  }
}
