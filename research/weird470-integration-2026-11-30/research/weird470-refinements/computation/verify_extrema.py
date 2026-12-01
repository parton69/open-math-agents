"""Check every enumerated maximum against the proved unbounded estimates."""
from pathlib import Path
import csv
import json

root = Path(__file__).resolve().parent
rows = list(csv.DictReader((root / "enumeration.csv").open()))
for row in rows:
    M = int(row["M"])
    E = int(row["max_E"])
    nf = int(row["nonfermat_max_E"])
    high = int(row["large_regime_max_E"])
    assert 3 * E < (M + 1) * (M + 2)
    assert 5 * nf < M * (M + 5)
    assert 2 * high**3 < 3 * M**5
    assert 368484741360099 * high**3 <= 388697347592000 * M**5
print(json.dumps({
    "exponents": len(rows),
    "abundant_pairs": sum(int(r["abundant_pairs_checked"]) for r in rows),
    "weird_count": sum(int(r["weird_count"]) for r in rows),
    "large_regime_count": sum(int(r["large_regime_count"]) for r in rows),
    "sharper_cubic_bound_verified_on_all_recorded_maxima": True,
    "optimal_cubic_bound_verified_on_all_recorded_maxima": True,
}, indent=2))
