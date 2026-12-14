# Isabelle/Typst · v0.5

[![Check PDF and HTML](https://github.com/tani/isabelle-typst/actions/workflows/check.yml/badge.svg)](https://github.com/tani/isabelle-typst/actions/workflows/check.yml)

Write a paper in an Isabelle/HOL theory and build it with Typst. A single
`isabelle build` checks the proof, produces a PDF, and exports a web page
with embedded CSS and SVG equations. A theorem printed in the paper is
retrieved from the proof context at the point where you cite it.

[Read the example](https://tani.github.io/isabelle-typst/) ·
[PDF](https://tani.github.io/isabelle-typst/document.pdf) ·
[Isabelle source](examples/paper/Paper.thy) ·
[執筆ガイド](SKILL.md)

The example proves that reversing a list twice gives the original list, then
uses that fact to prove injectivity. The article demonstrates local facts,
theorem links, highlighted Isar, an index and a bibliography.

## Build the example

The theory, bibliography, syntax definition and templates are included.
Run the full test suite from the repository root or an unpacked source archive.

```sh
scripts/test
```

This works offline with Bash, Isabelle2025-2 or Isabelle2026 (including HOL),
Typst 0.14.2, Python 3 and Poppler's `pdftotext` on PATH. The script uses a
temporary Isabelle user directory and requires no Git history, additional
checkout, TeX installation or remote Typst packages.

If you need the tools, the Nix flake supplies them. Initial provisioning
requires a network connection unless the inputs and packages are cached.

```sh
nix develop -c scripts/test
```

GitHub Actions builds the paper with only loopback networking after tool
setup. Successful builds on `main` publish the generated HTML and PDF to
GitHub Pages. Pull requests run the checks without deploying.

Look under `build/Isabelle*/examples/paper/output/` or download the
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

## Highlight Isabelle in Typst

The article template automatically highlights `isabelle`, `thy` and `isar`
listings. To use the syntax in a separate Typst project, copy
[isabelle.sublime-syntax](templates/isabelle.sublime-syntax) next to your
Typst file and add the following.

````typst
#set raw(syntaxes: ("isabelle.sublime-syntax",))
```isabelle
lemma twice: "rev (rev xs) = xs"
  by (induction xs) simp_all
```
````

This provides lexical highlighting for examples. Place declarations directly
in a theory for Isabelle to check them. The engine uses Isabelle's own tokens
for those declarations and their proofs.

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

Each theory contributes its own exports. Isabelle/Scala assembles them into
one Typst project for both output formats.

```mermaid
flowchart TD
    theory["Paper.thy"] --> ml["Isabelle/ML<br/>Check proofs and export"]
    ml --> source["typst/body.typ"]
    ml -->|When data is present| records["typst/records.jsonl"]
    source --> driver["Isabelle/Scala<br/>Assemble session files"]
    records --> driver
    driver --> project["body.typ + isabelle.json"]
    project --> typst["Typst<br/>Typeset the paper"]
    templates["root.typ + isabelle.typ"] --> typst
    typst --> pdf["document.pdf"]
    typst -->|Scala embeds CSS| html["index.html with SVG"]
    pdf --> pages["GitHub Actions<br/>Publish to GitHub Pages"]
    html --> pages
```

1. [Isabelle/ML](theories/typst.ML) resolves antiquotations in the proof
   context of each command. [Typst_IR](theories/typst_ir.ML) writes two
   session exports per theory. `typst/body.typ` holds authored markup and
   numbered calls into the template. `typst/records.jsonl` holds one data
   record per line and is omitted for theories with only raw markup.
   ML consumes the Pretty printer's YXML locally, keeps the visible tree,
   decodes symbols and quotes data before export.
2. [Isabelle/Scala](src/engine.scala) assembles the files in session order,
   copies the document assets, runs Typst for HTML and PDF, and embeds CSS.
   It joins the JSON lines into the existing `isabelle.json` array without
   parsing the records.
3. [The template](templates/isabelle.typ) resolves theory-local indices
   against the combined array. It numbers theorems in document order and
   checks duplicate labels and missing links across theories, including
   forward references. It then typesets math, code and links.

The generated project keeps the same filenames and JSON fields. Rebuild
sessions created with the earlier `typst/block/*` exports. If you maintain
a replacement `isabelle.typ`, port the `in-theory` helper and the document-wide
reference checks from the bundled template. A custom `root.typ` that uses
the bundled template requires no change.

Typst 0.14.2 HTML export is experimental. Equations are SVG, with limited
text selection and screen reader support.

v0.5 handles selected Isar declarations, proofs, headings, textual
antiquotations and Isabelle symbol controls. Other commands may be omitted.
LaTeX macros, arbitrary Isabelle document antiquotations and jEdit preview
are outside this version's scope. Only the formal statements and proofs
are checked by Isabelle. Native Typst formulas and prose are author supplied.
The [staging script](scripts/stage.py) adapts the ML and Scala interfaces
for the two supported Isabelle versions. Rerun it after editing the component
and use `isabelle build -c -D ../note` when changing shared templates.
