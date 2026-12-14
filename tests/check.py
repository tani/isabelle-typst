"""Regression tests on the actual session outputs, including link destinations."""
from html import unescape
from html.parser import HTMLParser
from pathlib import Path
from hashlib import sha256
import json
import re
import subprocess
import sys

from typst_pdf import lookup, objects, pdf_text, stream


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


def check_pdf_assets(pdf, notices):
    objs, trailer = objects(pdf)
    catalog = lookup(objs, trailer, b"Root")
    # Follow the attachment's name tree entry. A stray stream is not sufficient.
    entry = re.search(rb"/EmbeddedFiles\s*<<\s*/Names\s*\[\(THIRD_PARTY_NOTICES\.txt\) (\d+) 0 R", catalog)
    assert entry, "Missing third-party notices in the PDF attachment list"
    spec = objs[int(entry[1])]
    assert b"/Type /Filespec" in spec
    attachment = lookup(objs, spec, b"F")
    assert b"/Type /EmbeddedFile" in attachment and stream(attachment) == notices

    reviewed = {"LibertinusSerif-Regular", "LibertinusSerif-Italic", "LibertinusSerif-Bold",
                "NewCMMath-Book", "DejaVuSansMono", "DejaVuSansMono-Bold"}
    # Typst uses a direct ICCBased reference to the bundled sRGB-v4.icc.
    srgb = "c56e1685d888f5edb92fe07f2750f387f8fe8e91b32ff8fb0b56bfbbb9458353"
    faces = set()
    for obj in objs.values():
        header = obj.partition(b"\nstream\n")[0]
        if b"/ICCBased" in header:
            profile = stream(lookup(objs, header, b"ICCBased"))
            assert sha256(profile).hexdigest() == srgb, "Review ICC profile license"
        if re.search(rb"/Type /Font\b", header):
            name = re.search(rb"/BaseFont /([^\s]+)", obj)[1].decode("ascii")
            faces.add(re.sub(r"^[A-Z]{6}\+", "", name).removesuffix("-Identity-H"))
    assert faces and faces <= reviewed, ("Review font licenses", faces - reviewed)


example = Path(sys.argv[1])
base = example / "output" / "document"
data = json.loads((base / "isabelle.json").read_text())
html = (base / "index.html").read_text()
notice_file = Path(__file__).resolve().parents[1] / "THIRD_PARTY_NOTICES.txt"
notices = notice_file.read_bytes()
for term in (b"SIL OPEN FONT LICENSE", b"GUST Font License", b"LPPL Version 1.3c",
             b"Bitstream Vera Fonts Copyright", b"Arev Fonts Copyright", b"CC0 1.0 Universal",
             b"ISABELLE COPYRIGHT NOTICE", b"Apache License"):
    assert term in notices, term
assert (base / notice_file.name).read_bytes() == notices
section = re.search(r"<details>\s*<summary>Third-party notices</summary>\s*<pre>(.*?)</pre>", html, re.S)
assert section and unescape(section[1]).encode() == notices
assert "@font-face" not in html.lower(), "Review web font licenses"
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

full = base.with_suffix(".pdf").read_bytes()
check_pdf_assets(full, notices)
pdf = pdf_text(full)
assert "simp_all" in pdf, pdf
short = subprocess.check_output(
    ["typst", "compile", "--features", "html", "--input", "proofs=hide",
     "--format", "pdf", "root.typ", "-"], cwd=base)
check_pdf_assets(short, notices)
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

print("Verified third-party notices in the editable project, HTML and both PDFs")
print("Verified", example.name, len(facts), "theorems and", len(links.refs), "internal links")
