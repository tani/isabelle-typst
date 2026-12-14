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
