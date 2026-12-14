// Copyright (C) 2026 Masaya Taniguchi
// SPDX-License-Identifier: GPL-3.0-or-later

#import "isabelle.typ": article, subject-index
#show: article.with(title: "Reversing a list", subtitle: "Two consequences of structural induction")
#context if target() == "html" {
  html.elem("nav", [
    #link("https://github.com/tani/isabelle-typst/blob/main/examples/paper/Paper.thy")[Isabelle/HOL source]
    · #link("https://tani.github.io/isabelle-typst/document.pdf")[PDF]
  ])
}
#include "body.typ"
#subject-index()
#bibliography("references.bib", title: "References")

#context for (file, title) in (
  ("Isabelle-Typst-LICENSE.txt", "Isabelle/Typst · GPL-3.0-or-later"),
  ("THIRD_PARTY_NOTICES.txt", "Third-party notices"),
) {
  if target() == "html" {
    html.elem("details", {
      html.elem("summary", text(title))
      html.elem("pre", text(read(file)))
    })
  } else {
    pdf.attach(file, description: title, mime-type: "text/plain")
  }
}
