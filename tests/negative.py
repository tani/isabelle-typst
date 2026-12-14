# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: GPL-3.0-or-later

"""Each error must originate at the expected validation boundary."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    shutil.copytree(Path(sys.argv[1]) / "theories", root / "theories")
    # Isabelle suppresses all document variants if document_files is empty.
    (root / "document").mkdir()
    shutil.copy(Path(sys.argv[1]) / "templates/root.typ", root / "document")
    (root / "ROOT").write_text('session Typst_Error = HOL +\n'
        '  options [document = pdf, document_output = "output", document_build = typst]\n'
        '  directories "theories"\n  theories Typst Invalid\n'
        '  document_files "root.typ"\n')
    for source, expected in [
        ("@{thm absent_typst_fact}", "absent_typst_fact"),
        ("@{ref missing}", "Unresolved theorem reference"),
        ("@{theorem refl} @{theorem refl}", "Duplicate theorem label"),
        ("#noSuchTypstFunction()", "noSuchTypstFunction"),
    ]:
        (root / "Invalid.thy").write_text("theory Invalid imports Typst begin\n"
            + r"typst \<open>" + source + r"\<close>" + "\nend\n")
        proc = subprocess.run(["isabelle", "build", "-D", d],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if not proc.returncode or expected not in proc.stdout:
            raise SystemExit(proc.stdout + "\nExpected failure mentioning " + expected)
        print("Correctly rejected", source)
