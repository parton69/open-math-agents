"""Pack the two mesh-80 nodal bounds into small, fixed-width Lean numerals."""

from pathlib import Path
from replay import convex_dickman


def packed_rows(values, width=100, count=20):
    assert all(value < 2**width for value in values)
    return [
        hex(sum(value << (width * i) for i, value in enumerate(values[j:j + count])))
        for j in range(0, len(values), count)
    ]


def emit():
    rows = convex_dickman(80)
    source = """import Mathlib.Data.Nat.Basic

/-! Fixed-point nodal bounds. Regenerate the packed data with `make_data.py`. -/
namespace OMA.SharpAdjacent
"""
    for name, row in zip(("lowerData", "upperData"), rows):
        source += f"\ndef {name} : Array Nat := #[\n  "
        source += ",\n  ".join(packed_rows(row))
        source += "\n]\n"
    source += "\nend OMA.SharpAdjacent\n"
    Path(__file__).with_name("DickmanData.lean").write_text(source)


if __name__ == "__main__":
    emit()
