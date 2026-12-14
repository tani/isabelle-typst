// Copyright (C) 2026 Masaya Taniguchi
// SPDX-License-Identifier: 0BSD

import java.nio.file.{Files, Path, StandardCopyOption}
import scala.jdk.CollectionConverters.*
import scala.language.unsafeNulls
import scala.util.Using

/** Prepare the component for the running Isabelle release without editing the sources. */
object Stage {
  def main(args: Array[String]): Unit = {
    val version = sys.env("ISABELLE_NAME")
    require(Set("Isabelle2025-2", "Isabelle2026")(version), s"Unsupported release: $version")
    val dest = Path.of("build", version).toAbsolutePath

    for (name <- List("etc", "src", "templates", "theories", "examples",
                      "LICENSE", "THIRD_PARTY_NOTICES.txt")) {
      Using.resource(Files.walk(Path.of(name))) { paths =>
        for (src <- paths.iterator.asScala if !src.iterator.asScala.exists(_.toString == "output")) {
          val out = dest.resolve(src)
          if (Files.isDirectory(src)) Files.createDirectories(out)
          else Files.copy(src, out, StandardCopyOption.REPLACE_EXISTING)
        }
      }
    }

    def replace(file: String, old: String, replacement: String): Unit = {
      val path = dest.resolve(file)
      val text = Files.readString(path)
      require(text.contains(old) && text.indexOf(old) == text.lastIndexOf(old),
        s"Missing or ambiguous version adapter in $file: $old")
      Files.writeString(path, text.replace(old, replacement))
    }

    if (version == "Isabelle2025-2") {
      replace("theories/typst.ML", "Thy_Presentation.add_hook", "Thy_Info.add_presentation")
      replace("theories/typst.ML", "Symset.member Keyword.proof_kinds (Keyword.command_kind keywords name)",
        "Keyword.is_proof keywords name")
      replace("src/engine.scala", "Shasum.make_meta_info", "SHA1.shasum_meta_info")
      replace("src/engine.scala", "Shasum.make_sorted", "SHA1.shasum_sorted")
      replace("src/engine.scala",
        """File.find_files(out, follow_links = true, relative = true)
        .map(p => SHA1.digest(out + p) -> p.implode)""",
        """File.find_files(out.file, follow_links = true)
        .map(f => SHA1.digest(f) -> File.path(out.java_path.relativize(f.toPath)).implode)""")
    }
    println(dest)
  }
}
