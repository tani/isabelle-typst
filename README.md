# Isabelle/Typst · v0.5

[![Check PDF and HTML](https://github.com/tani/isabelle-typst/actions/workflows/check.yml/badge.svg)](https://github.com/tani/isabelle-typst/actions/workflows/check.yml)

Write a paper in an Isabelle/HOL theory and build it with Typst. A single
`isabelle build` checks the proof, produces a PDF, and exports a web page
with embedded CSS and SVG equations. A theorem printed in the paper is
retrieved from the proof context at the point where you cite it.

[Read the example](https://tani.github.io/isabelle-typst/) ·
[PDF](https://tani.github.io/isabelle-typst/document.pdf) ·
[Isabelle source](examples/paper/Paper.thy) ·
[執筆ガイド](SKILL.md) ·
[Development](DEVELOPMENT.md) ·
[GPL-3.0-or-later](#license) ·
[Third-party notices](THIRD_PARTY_NOTICES.txt)

The example proves that reversing a list twice gives the original list, then
uses that fact to prove injectivity. The article demonstrates local facts,
theorem links, highlighted Isar, an index and a bibliography.

The example includes the GPL and third-party notices at the end of the HTML
page and as PDF attachments. You can also [read the notices as plain text](https://tani.github.io/isabelle-typst/THIRD_PARTY_NOTICES.txt).
When adapting the example, review the licenses of any fonts or other assets
you add.

## Build the example

The document engine uses **Isabelle/HOL and Typst**. The example includes
its theory, bibliography, templates and syntax definition.

From the repository root, run `nix develop` to get the tools. Skip this step
if Isabelle2025-2 or Isabelle2026 with HOL, Typst 0.14.2 and Python 3 are
already on PATH. The setup script uses Python to adapt the component to
your Isabelle version.

```sh
stage=$(python3 scripts/stage.py)
isabelle components -u "$stage"
isabelle build -D "$stage/examples/paper"
```

The second command registers the staged component in your Isabelle user
configuration. Keep the staged directory in place while using it.
After setup, `isabelle build` checks the theory and generates both formats.

Open `$stage/examples/paper/output/` to find the following files.

| File under output | Contents |
| --- | --- |
| `document.pdf` | Typeset paper |
| `document/index.html` | Self-contained web page |
| `document/Isabelle-Typst-LICENSE.txt` | GPL for the included Isabelle/Typst source files |
| `document/THIRD_PARTY_NOTICES.txt` | Copyright and license notices for the example |
| `document/root.typ` | Editable layout and front matter |
| `document/body.typ` | Document in session order, with theory and line comments |
| `document/isabelle.json` | Structured Isabelle markup, printable values and source locations |
| `document/isabelle.typ`, `document/style.css` | Typst renderers and browser styling |

## Start a paper

After the setup above, create a session next to the repository. Run these
commands in the same shell so that `$stage` still points to the component.

```sh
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

Run `isabelle build -D ../note` from the repository root. To try a layout without
rechecking the theory, recompile the exported Typst project in a subshell.

```sh
(
  cd ../note/output/document || exit 1
  typst compile --features html --input proofs=hide root.typ short.pdf
)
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

This project maintains the grammar in the
[Sublime Text syntax definition format](https://www.sublimetext.com/docs/syntax.html).
It works directly in Typst. If you redistribute the grammar, preserve its
copyright and SPDX header and include a copy of the [GPL](LICENSE).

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

For the export format, compatibility notes and CI workflow, see
[Development](DEVELOPMENT.md#document-pipeline).

Typst 0.14.2 HTML export is experimental. Equations are SVG, with limited
text selection and screen reader support.

v0.5 handles selected Isar declarations, proofs, headings, textual
antiquotations and Isabelle symbol controls. Other commands may be omitted.
LaTeX macros, arbitrary Isabelle document antiquotations and jEdit preview
are outside this version's scope. Only the formal statements and proofs
are checked by Isabelle. Native Typst formulas and prose are author supplied.

## License

Copyright © 2026 Masaya Taniguchi.

Isabelle/Typst is free software. You may redistribute and modify its original
code, templates, example and syntax definition under the
[GNU General Public License](LICENSE), version 3 or, at your option, any later
version (`GPL-3.0-or-later`). It comes without any warranty.

Using the tool does not by itself put your own paper under the GPL.
The editable export includes copies of project files, such as
`isabelle.typ`, `style.css` and `isabelle.sublime-syntax`, with their own
license notices. The HTML also embeds the stylesheet. Keep these terms in
mind when redistributing those files. See [GPL section 2](LICENSE) and the
[third-party notices](THIRD_PARTY_NOTICES.txt) for other materials.
