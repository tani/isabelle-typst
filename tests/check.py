"""Regression tests on the actual session outputs, including link destinations."""
from html.parser import HTMLParser
from pathlib import Path
import json
import subprocess
import sys
import tempfile

class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.refs = set()

    def handle_starttag(self, tag, attrs):
        props = dict(attrs)
        # Bibliographic links may point outside the page. Rendering must work offline.
        if tag != "a":
            for attr in ("src", "href", "xlink:href", "poster", "srcset"):
                if attr in props:
                    assert props[attr].startswith(("#", "data:")), (tag, attr, props[attr])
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
css = (base / "style.css").read_text()
assert css in html and "@import" not in css.lower() and "url(" not in css.lower()
pdf = subprocess.check_output(["pdftotext", str(base.with_suffix(".pdf")), "-"], text=True)
assert "Theorem 1" in pdf, pdf
facts = [x["ref"] for x in data if x["kind"] == "theorem"]
assert '"notation"' in json.dumps(data) and '"block"' in json.dumps(data)
if example.name == "paper":
    assert facts == ["twice", "cancel"]
    assert "palindrome" in [x["ref"] for x in data if x["kind"] == "thm"]
    assert "induction" in html and "simp_all" in html
    assert not any(x["ref"] == "qed" for x in data)
    assert 'function <span><svg' in html
    with tempfile.TemporaryDirectory() as tmp:
        short = Path(tmp) / "short.pdf"
        subprocess.run(["typst", "compile", "--features", "html", "--input", "proofs=hide",
                        "root.typ", str(short)], cwd=base, check=True)
        summary = subprocess.check_output(["pdftotext", str(short), "-"], text=True)
        assert "simp_all" not in summary and "Theorem 2" in summary and "lemma" in summary
    assert 'class="command"' in html and 'class="inner"' in html
    assert 'role="doc-bibliography"' in html and "Nipkow" in pdf
    assert len([i for i in links.refs if i.startswith("ix-")]) == 3
else:
    assert facts == ["tree_existence", "parse_tree_sound", "parse_tree_iff",
                     "tree_parser_correct", "crossed_witness"]
    assert "∖" in next(x["value"] for x in data if x["ref"] == "crossed_witness")
print("Verified", example.name, len(facts), "theorems and", len(links.refs), "internal links")
