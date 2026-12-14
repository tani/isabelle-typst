# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: GPL-3.0-or-later

"""Prepare a component for one Isabelle version, leaving the sources unchanged."""
from pathlib import Path
import shutil
import subprocess

root = Path(__file__).resolve().parents[1]
version = subprocess.check_output(["isabelle", "version"], text=True).strip()
if version not in {"Isabelle2025-2", "Isabelle2026"}:
    raise SystemExit(f"Unsupported Isabelle version {version!r}")

dest = root / "build" / version


for directory in ("etc", "src", "templates", "theories", "examples"):
    shutil.copytree(root / directory, dest / directory, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("output"))
for name in ("LICENSE", "THIRD_PARTY_NOTICES.txt"):
    shutil.copy2(root / name, dest)


def replace(file, old, new):
    path = dest / file
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"Missing or ambiguous version adapter in {file}: {old}")
    path.write_text(text.replace(old, new))


if version == "Isabelle2025-2":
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
print(dest)
