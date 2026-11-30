"""Fail unless each printed dependency set uses only Lean's standard axioms."""
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
blocks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text)
if not blocks:
    raise SystemExit("No axiom audit results found")
for block in blocks:
    axioms = {item.strip() for item in block.split(",") if item.strip()}
    if unexpected := axioms - allowed:
        raise SystemExit(f"Unexpected axioms: {sorted(unexpected)}")
if "error:" in text:
    raise SystemExit("Lean reported an audit error")
print(f"Checked {len(blocks)} declarations: standard axioms only.")
