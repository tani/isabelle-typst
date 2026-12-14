# Isabelle/Typst · v0.5

[![Check PDF and HTML](https://github.com/tani/isabelle-typst/actions/workflows/check.yml/badge.svg)](https://github.com/tani/isabelle-typst/actions/workflows/check.yml)

Write a paper in an Isabelle/HOL theory and build it with Typst. A single
`isabelle build` checks the proof, produces a PDF, and exports a web page
with embedded CSS and SVG equations. A theorem printed in the paper is
retrieved from the proof context at the point where you cite it.

* [Reversing a list](examples/paper/Paper.thy) demonstrates local facts,
  theorem links, highlighted Isar, an index and a bibliography.
* [Parsing with witnesses](examples/ccg/CCG.thy) imports the verified
  [CCG parser](https://github.com/tani/isabelle-ccg) and derives an example
  of crossed composition. The paper contains five checked results.

## Build the examples

With Nix flakes enabled, run these commands from a clone of this repository.

```sh
nix develop -c scripts/test
# Include the parser example and its pinned theory dependencies
git clone https://github.com/tani/isabelle-ccg.git ../isabelle-ccg
nix develop -c scripts/test ../isabelle-ccg
```

The test script uses a temporary Isabelle user directory. The flake supplies
Isabelle2025-2, Typst 0.14.2, Python and Poppler on the Linux CI runner.
The same script supports Isabelle2026 with these tools on PATH. The examples
require no TeX installation or changes to Isabelle itself.

Look under `build/Isabelle*/examples/{paper,ccg}/output/` or download the
`isabelle-typst` artifact from a successful [Actions run](https://github.com/tani/isabelle-typst/actions).

| File under output | Contents |
| --- | --- |
| `document.pdf` | Typeset paper |
| `document/index.html` | Self-contained HTML for the examples |
| `document/root.typ` | Editable layout and front matter |
| `document/body.typ` | Document in session order, with theory and line comments |
| `document/isabelle.json` | Structured Isabelle markup, printable values and source locations |
| `document/isabelle.typ`, `document/style.css` | Typst renderers and browser styling |

## Start a paper

In a Nix development shell, stage the component for your Isabelle version.
Registering it with `components -u` adds the staged path to your Isabelle
user configuration. Keep that directory in place while using it.

```sh
nix develop
stage=$(python3 scripts/stage.py)
isabelle components -u "$stage"
mkdir -p ../note/document
cp -R "$stage/theories" ../note/
cp "$stage/templates/root.typ" ../note/document/
```

Save the following session as `../note/ROOT`. Include at least one
`document_files` entry. Isabelle skips document generation for an empty file list.

```
session Note = HOL +
  options [document = pdf, document_build = typst, document_output = "output"]
  directories "theories"
  theories Typst Note
  document_files "root.typ"
```

Save the theory as `../note/Note.thy`.

```isabelle
theory Note imports Typst begin

section \<open>List reversal\<close>

text \<open>Consider the function @{term rev} on lists of type @{typ "'a list"}.\<close>

typst \<open>By @{ref twice}, this function is an @{idx involution}.\<close>

lemma twice: "rev (rev xs) = xs"
  by (induction xs) simp_all

typst \<open>@{theorem twice}\<close>

end
```

Run `isabelle build -D ../note`. To experiment with the layout without
rechecking the theory, recompile a copy of the exported Typst project.

```sh
cd ../note/output/document
typst compile --features html --input proofs=hide root.typ short.pdf
```

The HTML feature flag is required for both targets because the template
queries the current target. Make lasting layout changes in
`../note/document/root.typ` (relative to the repository) and rebuild.
The [paper template](examples/paper/document/root.typ) sets a title and
subtitle, includes the generated body, then appends the index and references.
A session can override `isabelle.typ` and `style.css` through `document_files`
or supply a variant-specific `root_<variant>.typ`.

## Writing conventions

Use ordinary Isabelle headings, `text` or `txt` for literal prose. Use
`typst ‹…›` for trusted Typst markup, including native math, links and lists.
Isabelle checks the following quotations in their local context.

| Expression | Result |
| --- | --- |
| `@{term "rev xs"}` | Term with local syntax |
| `@{typ "'a list"}` | Type |
| `@{prop "xs = ys"}` | Proposition |
| `@{thm twice}` | Inline statement of a single fact |

These additional forms belong inside `typst ‹…›`.

| Expression | Result |
| --- | --- |
| `@{theorem twice}` | Numbered theorem with a unique document label |
| `@{ref twice}` | Hyperlink, including forward references |
| `@{idx "list reversal"}` | Index entry linked from `#subject-index()` |
| `@{cite concrete}` | Citation resolved by Typst's `#bibliography` |

Put a proof or declaration between `(*<*)` and `(*>*)` to omit it from the
presentation. Isabelle still checks it. The short PDF option above hides all
rendered proof commands while retaining statements. Neither method is a
confidentiality mechanism.

## How it works and current limits

1. [Isabelle/ML](theories/typst.ML) visits presentation segments, reads
   antiquotations and exports the symbolic Pretty tree and Isar tokens.
2. [Isabelle/Scala](src/engine.scala) implements a `Document_Build.Engine`,
   orders the exports, validates theorem references and writes JSON plus
   Typst source. Data from Isabelle is rendered as data. Only authored
   Typst markup and templates are evaluated by Typst.
3. [The template](templates/isabelle.typ) typesets math, highlights commands
   and builds links. Typst 0.14.2 HTML export is experimental. Equations
   are SVG, with limited text selection and screen reader support.

v0.5 handles selected Isar declarations, proofs, headings, textual
antiquotations and Isabelle symbol controls. Other commands may be omitted.
LaTeX macros, arbitrary Isabelle document antiquotations and jEdit preview
are outside this version's scope. Only the formal statements and proofs
are checked by Isabelle. Native Typst formulas and prose are author supplied.
The [staging script](scripts/stage.py) adapts the ML and Scala interfaces
for the two supported Isabelle versions. Rerun it after editing the component
and use `isabelle build -c -D ../note` when changing shared templates.
