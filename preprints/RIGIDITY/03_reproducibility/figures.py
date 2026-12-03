"""Draw the two explanatory schematics in editable vectors and PNG."""
from pathlib import Path
import sys

import fitz


directory = Path(__file__).resolve().parents[1] / "01_manuscript/figures"
directory.mkdir(exist_ok=True)
ink = (0.12, 0.16, 0.20)
teal = (0.07, 0.34, 0.36)
muted = (0.28, 0.34, 0.39)
rule = (0.66, 0.71, 0.73)
pale = (0.87, 0.93, 0.93)
white = (1, 1, 1)


def label(page, x, y, message, size=10, *, bold=False, color=ink):
    font = "hebo" if bold else "helv"
    offset = fitz.get_text_length(message, fontname=font, fontsize=size) / 2
    page.insert_text((x - offset, y), message, fontsize=size, fontname=font, color=color)


def save(document, page, name):
    document.save(directory / f"{name}.pdf")
    page.get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False).save(directory / f"{name}.png")
    document.close()


def intersections(spanish=False):
    document = fitz.open()
    page = document.new_page(width=436, height=174)
    label(page, 259, 16, "Bloques del sistema de los tres colores positivos" if spanish
          else "Blocks in the three-positive-color system", size=11, bold=True)
    left, top, dx, dy = 118, 47, 94, 32
    label(page, 56, 85, "Bloques internos" if spanish else "Internal blocks", bold=True)
    label(page, 56, 99, "que usa el sistema" if spanish else "shared with the", size=9, color=muted)
    label(page, 56, 112, "con el color 0" if spanish else "system with color 0", size=9, color=muted)
    for col in range(3):
        label(page, left + (col + 0.5) * dx, 35, str(col + 1), color=muted)
    for row in range(3):
        y = top + row * dy
        label(page, left - 12, y + dy / 2 + 3, str(row + 1), color=muted)
        for col in range(3):
            x = left + col * dx
            highlight = (row, col) == (1, 2)
            page.draw_rect((x, y, x + dx, y + dy), color=rule,
                           fill=pale if highlight else None, width=0.6)
            center = (x + dx / 2 - (12 if highlight else 0), y + dy / 2)
            page.draw_circle(center, 3.1, color=teal if highlight else ink,
                             fill=teal if highlight else ink, width=0.6)
            if highlight:
                label(page, center[0] + 21, center[1] + 3, "(2, 3)", size=9, bold=True, color=teal)
    label(page, 259, 162, "Un punto representa un vértice del color positivo." if spanish
          else "A dot represents one vertex of the positive color.", size=9, color=muted)
    save(document, page, "intersection-cells-es" if spanish else "intersection-cells")


def placements(spanish=False):
    document = fitz.open()
    page = document.new_page(width=462, height=155)
    titles = ["Three current cells", "Two current cells", "One current cell"]
    notes = [
        ("Complete the bulk types", "using the reserved pairs."),
        ("Hold the labeled current pair fixed", "and choose the later vertex."),
        ("Match two lists of later endpoints", "at each current vertex."),
    ]
    if spanish:
        titles = ["Tres celdas actuales", "Dos celdas actuales", "Una celda actual"]
        notes = [
            ("Se completan los tipos densos", "con los pares reservados."),
            ("Se fija el par actual etiquetado", "y se elige el vértice posterior."),
            ("Se emparejan dos listas", "de extremos en cada raíz."),
        ]
    for panel, (title, (line1, line2)) in enumerate(zip(titles, notes)):
        x = (panel + 0.5) * 154
        if panel:
            page.draw_line((panel * 154, 18), (panel * 154, 115), color=rule, width=0.6)
        label(page, x, 16, title, size=11, bold=True)
        nodes = [(x - 30, 80), (x + 30, 80), (x, 35)]
        current = [(True, True, True), (True, True, False), (False, False, True)][panel]
        for first, second in ((0, 1), (0, 2), (1, 2)):
            fixed = (panel == 1 and (first, second) == (0, 1)) or (panel == 2 and second == 2)
            page.draw_line(nodes[first], nodes[second], color=teal if fixed else ink,
                           width=2 if fixed else 0.9)
        for node, active in zip(nodes, current):
            page.draw_circle(node, 5.3, color=ink, fill=ink if active else white, width=1)
        label(page, x, 104, line1, size=9)
        label(page, x, 117, line2, size=9)
    page.draw_circle((163, 140), 4.1, color=ink, fill=ink)
    label(page, 202, 143, "Celda actual" if spanish else "Current cell", size=9, color=muted)
    page.draw_circle((247, 140), 4.1, color=ink, fill=white)
    label(page, 282, 143, "Celda posterior" if spanish else "Later cell", size=9, color=muted)
    save(document, page, "scale-placements-es" if spanish else "scale-placements")


if __name__ == "__main__":
    languages = sys.argv[1:] or ["en", "es"]
    if any(language not in {"en", "es"} for language in languages):
        raise SystemExit("Expected en or es")
    for language in languages:
        intersections(language == "es")
        placements(language == "es")
