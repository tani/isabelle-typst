"""Regression tests on the actual session outputs, including link destinations."""
from html.parser import HTMLParser
from pathlib import Path
import json
import subprocess
import sys

class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.refs = set()

    def handle_starttag(self, tag, attrs):
        props = dict(attrs)
        if "id" in props:
            self.ids.add(props["id"])
        href = props.get("href", "")
        if tag == "a" and href.startswith("#"):
            self.refs.add(href[1:])

example = Path(sys.argv[1])
base = example / "output" / "document"
data = json.loads((base / "isabelle.json").read_text())
html = (base / "index.html").read_text()
links = Links()
links.feed(html)
assert not links.refs - links.ids, links.refs - links.ids
assert "thm-1" in links.refs
assert "<svg" in html and "<style>" in html
pdf = subprocess.check_output(["pdftotext", str(base.with_suffix(".pdf")), "-"], text=True)
assert "Theorem 1" in pdf, pdf
facts = [x["ref"] for x in data if x["kind"] == "theorem"]
assert '"notation"' in json.dumps(data) and '"block"' in json.dumps(data)
if example.name == "paper":
    assert facts == ["twice", "cancel"]
    assert "palindrome" in [x["ref"] for x in data if x["kind"] == "thm"]
    assert "induction" in html and "simp_all" in html and "metis" not in html
    assert 'class="command"' in html and 'class="inner"' in html
    assert 'role="doc-bibliography"' in html and "Nipkow" in pdf
    assert len([i for i in links.refs if i.startswith("ix-")]) == 3
else:
    assert facts == ["tree_existence", "parse_tree_sound", "parse_tree_iff",
                     "tree_parser_correct", "crossed_witness"]
    assert "∖" in next(x["value"] for x in data if x["ref"] == "crossed_witness")
print("Verified", example.name, len(facts), "theorems and", len(links.refs), "internal links")
