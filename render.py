# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab", "fonttools"]
# ///
"""Rebuild the typeset note with Tectonic, ReportLab and pypdf. Run from project root."""

from argparse import ArgumentParser
from datetime import datetime, timezone
from io import BytesIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

from check import lean_data, require
from check_paper import price_rows, reduce_rows


def page_marks(index, section, count):
    stream = BytesIO()
    page = canvas.Canvas(stream, pagesize=(612, 792), invariant=1)
    page.setFont("Helvetica-Bold", 9)
    page.setFillColor(HexColor("#006A68"))
    page.drawString(72, 749, "A50     /     QUANTUM ERROR CORRECTION")
    page.setFillColor(HexColor("#435E6A"))
    page.setFont("Helvetica", 9)
    page.drawRightString(540, 749, section)
    page.setLineWidth(0.65)
    page.setStrokeColor(HexColor("#A5BBB9"))
    for y in [740, 62]:
        page.line(72, y, 540, y)
    page.drawString(72, 45, "Golay logical zero   /   CNOT count and depth")
    page.drawRightString(540, 45, f"{index}   /   {count}")
    page.save()
    return PdfReader(stream).pages[0]


def validate_pdf(pdf):
    """Check what is actually printed, including the directions of all 44 arrows."""
    def compact(text):
        return "".join(text.split())

    first, construction, count = [compact(pdf.pages[i].extract_text()) for i in (0, 1, 6)]
    require("g(D)=∞(D<5),37≤g(5)≤44,37≤g(D)≤43(D≥6)." in first, "printed bounds")
    groups, last = [compact(pdf.pages[i].extract_text()) for i in (9, 10)]
    for row in price_rows():
        require(",".join(map(str, row)) in groups, "printed price table")
    require("28,418triples" in groups, "printed triple count")
    for claim in ("205nondecreasing", "43cases", "In42cases",
                  "everycircuitneedsatleast37CNOTs."):
        require(claim in last, f"printed conclusion: {claim}")
    hs, layers = lean_data("Five")
    rows = ["H" + ",".join(map(str, hs)) + str(len(hs))]
    for i, layer in enumerate(layers, 1):
        rows.append(str(i) + "".join(f"{a}→{b}" for a, b in layer) + str(len(layer)))
    require("".join(rows) in construction, "printed circuit table")
    masks = reduce_rows([3189 << i for i in range(12)])
    for start in (0, 6):
        require(",".join(map(str, masks[start:start+6])) in construction, "printed mask row")
    table = """0 3 any any 8
               0 2 ≤ 1 h = 0 3
               0 2 ≤ 1 h = 1 4 if f = k = 1, otherwise 5
               1 3 any any 4
               1 2 ≤ 2 any h
               1 1 2 any 1 − k"""
    require(compact(table) in count, "printed transfer table")
    require("253=11W≤7E=7(3m−69),21m≥736,m≥36" in count, "printed count inequality")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare a fresh PDF with the tracked one")
    args = parser.parse_args()
    epoch = int(datetime(2026, 12, 19, tzinfo=timezone.utc).timestamp())
    with TemporaryDirectory() as work:
        subprocess.run(["tectonic", "A50.tex", "--outdir", work], check=True,
                       env=dict(os.environ, SOURCE_DATE_EPOCH=str(epoch)))
        pdf = PdfReader(BytesIO((Path(work) / "A50.pdf").read_bytes()))
    sections = [
        "Results and model", "Construction and certificate", "Pauli labels and cuts",
        "Leaf suppression", "The distance bound", "Seven-terminal cuts", "The bound of 36",
        "Individual omissions", "Vertex multiplicities", "The ten groups", "Excluding 36 gates",
        "Open questions", "Verification and references",
    ]
    writer = PdfWriter()
    for i, (page, title) in enumerate(zip(pdf.pages, sections, strict=True), 1):
        writer.add_page(page).merge_page(page_marks(i, title, len(sections)))
        writer.add_outline_item(title=title, page_number=i - 1)
    writer.add_metadata({
        "/Title": pdf.metadata.title,
        "/Author": pdf.metadata.author,
        "/Subject": "Partial results for Open Quantum Problems A50",
    })
    out = Path("output/pdf/A50.pdf")
    out.parent.mkdir(parents=True, exist_ok=True)
    data = BytesIO()
    writer.write(data)
    rebuilt = PdfReader(BytesIO(data.getvalue()))
    validate_pdf(rebuilt)
    if args.check:
        reference = PdfReader(out)
        validate_pdf(reference)
        if len(reference.pages) != len(rebuilt.pages):
            raise SystemExit("Page count changed")
        for i, (left, right) in enumerate(zip(reference.pages, rebuilt.pages, strict=True), 1):
            if (left.extract_text() != right.extract_text() or left.mediabox != right.mediabox
                    or left.get_contents().get_data() != right.get_contents().get_data()):
                raise SystemExit(f"Typeset text or drawing commands changed on page {i}")
        print(f"Checked {len(reference.pages)} pages against A50.tex, including the circuit, transfer and price tables.")
    else:
        out.write_bytes(data.getvalue())
        print(f"Wrote {len(sections)} pages to {out}.")


if __name__ == "__main__":
    main()
