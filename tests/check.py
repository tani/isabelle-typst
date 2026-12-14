"""Regression tests on the actual session outputs, including link destinations."""
from html.parser import HTMLParser
from pathlib import Path
import json
import re
import subprocess
import sys

from typst_pdf import pdf_text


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
facts = [x["ref"] for x in data if x["kind"] == "theorem"]
assert '"notation"' in json.dumps(data) and '"block"' in json.dumps(data)
assert facts == ["twice", "cancel"]
assert "palindrome" in [x["ref"] for x in data if x["kind"] == "thm"]
assert "induction" in html and "simp_all" in html
assert not any(x["ref"] == "qed" for x in data)
assert 'function <span><svg' in html
assert 'class="command"' in html and 'class="inner"' in html
assert 'role="doc-bibliography"' in html
assert len([i for i in links.refs if i.startswith("ix-")]) == 3
listing = html.split('<code data-lang="isabelle">', 1)[1].split("</code>", 1)[0]
assert len(set(re.findall(r"color: (#[a-f0-9]+)", listing))) >= 3
assert '>value</span>' in listing

pdf = pdf_text(base.with_suffix(".pdf").read_bytes())
assert "simp_all" in pdf, pdf
short = subprocess.check_output(
    ["typst", "compile", "--features", "html", "--input", "proofs=hide",
     "--format", "pdf", "root.typ", "-"], cwd=base)
summary = pdf_text(short)
assert "simp_all" not in summary, summary
for text in (pdf, summary):
    normalized = " ".join(text.split())
    for expected in ("Theorem 1 twice", "Theorem 2 cancel", "lemma twice", "Nipkow",
                     'value "rev [1, 2, 1 :: nat]"'):
        assert expected in normalized, (expected, normalized)

# A metadata-only match must never satisfy a page-text assertion.
probe = subprocess.check_output(
    ["typst", "compile", "--format", "pdf", "-", "-"],
    input=b'#set document(title: "MetadataOnly")\nFirst page\n#pagebreak()\nSecond page')
assert pdf_text(probe) == "First page\nSecond page"

print("Verified", example.name, len(facts), "theorems and", len(links.refs), "internal links")
