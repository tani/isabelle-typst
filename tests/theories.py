# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: GPL-3.0-or-later

"""Check independent theory fragments, Unicode, quoting and document-wide references."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

stage = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    shutil.copytree(stage / "theories", root / "theories")
    (root / "document").mkdir()
    shutil.copy(stage / "templates/root.typ", root / "document")
    (root / "document/LICENSE").write_text("Author's own license")
    (root / "ROOT").write_text('''session Typst_Theories = HOL +
  options [document = pdf, document_build = typst, document_output = "output"]
  directories "theories"
  theories Typst First Middle Last
  document_files "root.typ" "LICENSE"
''')
    (root / "First.thy").write_text(r'''theory First imports Typst begin
section \<open>First result\<close>
typst \<open>See @{ref last_fact} before @{theorem refl}.\<close>
text \<open>#panic("literal") \<alpha> \<A> \<Longrightarrow> back\slash
Second line.\<close>
end
''')
    (root / "Middle.thy").write_text(r'''theory Middle imports First begin
typst \<open>*No data in this theory.*\<close>
end
''')
    (root / "Last.thy").write_text(r'''theory Last imports Middle begin
section \<open>Last result\<close>
lemma last_fact: "rev [] = []" by simp
typst \<open>@{theorem last_fact} See @{ref refl}.\<close>
end
''')
    subprocess.run(["isabelle", "build", "-D", d], check=True)
    out = root / "output/document"
    assert (out / "LICENSE").read_text() == "Author's own license"
    assert (out / "Isabelle-Typst-LICENSE.txt").read_bytes() == (stage / "LICENSE").read_bytes()
    data = json.loads((out / "isabelle.json").read_text())
    body = (out / "body.typ").read_text()
    html = (out / "index.html").read_text()
    assert [x["ref"] for x in data if x["kind"] == "theorem"] == ["refl", "last_fact"]
    assert [x["value"] for x in data if x["kind"] == "section"] == ["First result", "Last result"]
    prose = "".join(x["value"] for x in data if x["kind"] == "prose")
    assert prose == '#panic("literal") α 𝒜 ⟹ back\\slash\nSecond line.', repr(prose)
    assert "panic" not in body and "panic" in html
    assert html.index("First result") < html.index("No data in this theory.") < html.index("Last result")
    assert 'href="#thm-2"' in html and 'href="#thm-1"' in html
    # Check the ML exports independently of Scala file assembly.
    exports = root / "exports"
    subprocess.run(["isabelle", "export", "-n", "-d", d, "-O", str(exports),
                    "-x", "*:typst/**", "Typst_Theories"], check=True)
    fragments = sorted(exports.rglob("records.jsonl"))
    assert len(fragments) == 2, fragments
    assert [json.loads(line) for f in fragments for line in f.read_text().splitlines()] == data
    sources = list(exports.rglob("body.typ"))
    assert len(sources) == 3 and all(f.read_text() in body for f in sources)
    print("Verified theory order, global references, symbols and literal prose")
