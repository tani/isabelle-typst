# Developing Isabelle/Typst

For authoring a paper, see the [README](README.md#start-a-paper).
Run the commands below from the repository root.

## Headless Isabelle with Nix

The default development shell uses [isabelle-headless](nix/isabelle-headless.nix).
To build the same package on its own and inspect its runtime dependencies,
run the following from the repository root.

```sh
out=$(nix build --no-update-lock-file --no-link --print-out-paths .#isabelle-headless)
"$out/bin/isabelle" version
nix path-info -Sh "$out"
nix-store -qR "$out" | sort
```

The package uses the pinned nixpkgs recipe and the upstream Isabelle archive.
It omits VSCodium, the VS Code extension and the desktop entry. It keeps the
jEdit classes used by Isabelle/Scala. On Linux, both Isabelle and its Scala
build tools use headless OpenJDK 21. This JDK omits the native font manager,
so the Linux package skips AWT font registration when opening the build
store. Typst handles fonts for this project. Use a desktop installation for
Isabelle tools that rely on Java font rendering. The JVM runs in headless
mode on all supported platforms.

The upstream archive still contains editor files during unpacking. Nix
builds a separate HOL heap for this package and can reuse it across local
runs. The size reported by `nix path-info -Sh` includes transitive runtime
dependencies. Initial downloads and build-time tools can differ.

## Run the tests

```sh
nix develop --no-update-lock-file -c scripts/test
```

The [flake](flake.nix) supplies Isabelle/HOL and Typst. Provisioning may
need network access on the first run. With Bash, Isabelle2025-2 or
Isabelle2026 with HOL and Typst 0.14.2 on PATH, run `scripts/test` directly.
The suite works offline from a source archive. Both Scala scripts run with
`isabelle scala`, which supplies the compiler, JDK and classpath.
[Check.scala](tests/Check.scala) uses Isabelle/Scala JSON and jsoup for
the structured export and the HTML document.

[The test script](scripts/test) registers the component in a temporary
Isabelle user directory. It points the TeX, bibliography and index commands
at `/bin/false` so any attempt to invoke them fails. Builds use a single
Isabelle worker. The generated project remains under
`build/Isabelle*/examples/paper/output/` for inspection.

| Check | What it verifies |
| --- | --- |
| [Paper](tests/Check.scala) | Visible and hidden proofs, theorem labels, highlighted code, bibliography, internal HTML links and embedded assets |
| [Multiple theories](tests/theories) | Session order, forward references, literal text, Unicode and agreement between ML exports and the assembled document |
| [Expected failures](scripts/test) | Unknown facts, unresolved links, duplicate labels and invalid Typst commands |

### PDF checks

The PDF checks read the actual output bytes using Isabelle’s bundled iText.
`PdfReader` follows the cross-reference table and page tree, reads the
attachment name tree and decompresses page streams. `PdfContentParser`
identifies the text operands of `Tj` and `TJ`. The checks decode those
operands through each selected font’s `ToUnicode` map. This avoids the
width calculations in iText’s text extractor, which fail for this fixture.
Bookmarks, metadata and attachments do not count as page text.

The checks require `simp_all` in the full paper and its absence in the
`proofs=hide` build. Both versions must retain the theorem labels, lemma,
example listing and bibliography. A separate two-page document checks page
order and ensures the title in the PDF metadata stays out of the page text.

To repeat the paper checks on existing output, run the following in the
development shell.

```sh
isabelle scala tests/Check.scala build/Isabelle*/examples/paper
```

Select one version explicitly if both staged directories exist. The reader
targets this fixture's Typst 0.14.2 PDF layout, including
Identity-H fonts with `bfchar` mappings. When updating
Typst, check the emitted structure and inspect the rendered pages for layout
changes. Text checks alone cannot detect clipping or bad line breaks.

## Document pipeline

See the [build diagram](README.md#how-it-works-and-current-limits).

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

## Editing the component

[The staging script](scripts/Stage.scala) copies the component into
`build/<Isabelle version>/` and adapts ML and Scala interfaces for
Isabelle2025-2. Edit the tracked sources and rerun the script. Each
compatibility replacement must match exactly once. When changing shared
templates, force a clean build of the affected session.

```sh
stage=$(isabelle scala scripts/Stage.scala)
isabelle components -u "$stage"
isabelle build -c -D "$stage/examples/paper"
```

This manual workflow registers the component in your own Isabelle
configuration. Use `scripts/test` for an isolated test run.

## Licensing the exported files

We label original project sources with `SPDX-License-Identifier: 0BSD`
to make their terms easy to identify. Redistributors can omit these headers.
The syntax definition is maintained in
[templates/isabelle.sublime-syntax](templates/isabelle.sublime-syntax).
Its first two lines are the YAML directive and document separator. Keep
the header below them so the syntax loader can read the file.

Staging copies [LICENSE](LICENSE) to the component root. The engine writes
it as `Isabelle-Typst-LICENSE.txt` alongside the exported templates. This
name is reserved so a paper can supply its own `LICENSE` via `document_files`.
The example embeds the library license and third-party notices separately
in HTML and PDF. Other papers choose their own publication notices.

## Third-party materials

[THIRD_PARTY_NOTICES.txt](THIRD_PARTY_NOTICES.txt) is the single source for
the example. Staging copies it to the component root. The example's
[ROOT](examples/paper/ROOT) includes it in the editable project and
[root.typ](examples/paper/document/root.typ) embeds it in both formats.

Before updating Typst or changing fonts, check the version and checksum of
`typst-assets` in Typst's Cargo.lock. Compare its NOTICE and the font metadata
with the faces in the PDF and the glyphs used for HTML equations. Check ICC
profiles and any added styles, images or third-party code. Update the notices,
including copyright statements, attribution, license texts and source links,
then update the reviewed font list in [tests/Check.scala](tests/Check.scala).
Keep the upstream notices for separately installed tools distinct from the
assets included in the paper.

The test script disables system font discovery and clears custom font paths
for reproducible exports. The tests compare both repository texts byte for byte
with the editable copies, decoded HTML and attachments in both PDFs. They flag
unexpected PDF fonts and CSS web fonts for review. These checks cover this
example and do not audit new assets automatically.

## Continuous integration and publishing

[GitHub Actions](.github/workflows/check.yml) provisions the locked Nix
environment. It checks the Linux runtime closure for Electron, GTK 3 and 4,
GStreamer and Python 3, then runs the suite with only loopback networking for
communication between Isabelle/Scala and Isabelle/ML. The
[workflow runs](https://github.com/tani/isabelle-typst/actions) retain the
complete `isabelle-typst` artifact, including the editable Typst project.
Successful builds on `main` publish `document/index.html`, `document.pdf`,
`document/Isabelle-Typst-LICENSE.txt` and `document/THIRD_PARTY_NOTICES.txt`
at the root of [GitHub Pages](https://tani.github.io/isabelle-typst/).
Pull requests run the checks without deploying.
