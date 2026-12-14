# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: GPL-3.0-or-later

"""Read text from the PDF 1.7 subset emitted by Typst 0.14.2 for our test paper."""

import re
import struct
import zlib


def objects(pdf):
    """Use the classic cross-reference table so stream bytes cannot fake objects."""
    trailer = re.search(rb"startxref\s+(\d+)\s+%%EOF\s*\Z", pdf)
    if not pdf.startswith(b"%PDF-") or not trailer:
        raise ValueError("Missing PDF header or trailer")
    start = int(trailer[1])
    table, _, info = pdf[start:].partition(b"trailer")
    rows = table.splitlines()
    if not table.startswith(b"xref\n0 ") or int(rows[1].split()[1]) != len(rows) - 2:
        raise ValueError("Expected one complete xref table")
    offsets = {int(row[:10]): i for i, row in enumerate(rows[2:]) if row.endswith(b" n")}
    positions = sorted(offsets) + [start]
    result = {}
    for pos, end in zip(positions, positions[1:]):
        number = offsets[pos]
        obj = pdf[pos:end].strip()
        header = b"%d 0 obj\n" % number
        if not obj.startswith(header) or not obj.endswith(b"endobj"):
            raise ValueError(f"Invalid PDF object {number}")
        result[number] = obj[len(header):-6].rstrip()
    return result, info


def lookup(objects, data, key):
    ref = re.search(rb"/" + key + rb"\s+(\d+) 0 R\b", data)
    if not ref:
        raise ValueError(f"Missing indirect reference for {key!r}")
    return objects[int(ref[1])]


def stream(obj):
    header, _, payload = obj.partition(b"\nstream\n")
    size = int(re.search(rb"/Length (\d+)", header)[1])
    if payload[size:].strip() != b"endstream":
        raise ValueError("Incorrect PDF stream length")
    if b"/Filter" not in header:
        return payload[:size]
    if b"/Filter /FlateDecode" not in header:
        raise ValueError("Unsupported PDF compression")
    return zlib.decompress(payload[:size])


def cmap(font, objects):
    data = stream(lookup(objects, font, b"ToUnicode"))
    if b"/Identity-H" not in font or b"beginbfrange" in data:
        raise ValueError("Expected Identity-H fonts with bfchar mappings")
    return {int(src, 16): bytes.fromhex(dst.decode()).decode("utf-16-be")
            for block in re.findall(rb"(?s)beginbfchar(.*?)endbfchar", data)
            for src, dst in re.findall(rb"<(\w{4})>\s*<(\w+)>", block)}


def unescape(match):
    code = match[1]
    if code.isdigit():
        return bytes([int(code, 8)])
    return {b"n": b"\n", b"r": b"\r", b"t": b"\t", b"b": b"\b", b"f": b"\f"}.get(code, code)


def page_text(page, objects):
    fonts = {name: cmap(objects[int(ref)], objects)
             for name, ref in re.findall(rb"/(f\d+) (\d+) 0 R", page)}
    content = stream(lookup(objects, page, b"Contents"))
    # Typst selects a font inside each text object. Ignore kerning in TJ arrays.
    for block in re.findall(rb"(?ms)^BT\n(.*?)^ET$", content):
        font = fonts[re.search(rb"/(f\d+) [\d.]+ Tf", block)[1]]
        for operands in re.findall(rb"(?m)^(.+) T[Jj]$", block):
            for token in re.findall(rb"\((?:\\.|[^\\()])*\)|<[0-9A-Fa-f]+>", operands):
                if token.startswith(b"<"):
                    raw = bytes.fromhex(token[1:-1].decode())
                else:
                    raw = re.sub(rb"\\([0-7]{1,3}|.)", unescape, token[1:-1])
                yield "".join(font[cid] for cid, in struct.iter_unpack(">H", raw))


def pdf_text(pdf):
    """Decode page content in drawing order, excluding metadata and bookmarks."""
    objs, trailer = objects(pdf)
    catalog = lookup(objs, trailer, b"Root")
    pages = lookup(objs, catalog, b"Pages")
    kids = re.search(rb"/Kids\s*\[([^]]+)\]", pages)[1]
    refs = re.findall(rb"(\d+) 0 R", kids)
    if not refs or len(refs) != int(re.search(rb"/Count (\d+)", pages)[1]):
        raise ValueError("Expected a flat PDF page tree")
    return "\n".join("".join(page_text(objs[int(ref)], objs)) for ref in refs)
