"""Each error must originate at the expected validation boundary."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    shutil.copytree(Path(sys.argv[1]) / "theories", root / "theories")
    (root / "ROOT").write_text('session Typst_Error = HOL +\n'
        '  options [document = pdf, document_build = typst]\n'
        '  directories "theories"\n  theories Typst Invalid\n')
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
