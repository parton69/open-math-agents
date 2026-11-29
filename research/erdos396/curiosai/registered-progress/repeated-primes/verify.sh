#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: %s /path/to/formal-conjectures\n' "$0" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$1" && pwd)
log=$(mktemp)
trap 'rm -f "$log"' EXIT

(
  cd "$checkout"
  lake env lean -j 1 -M 7500 "$root/lean/RepeatedPrimes.lean"
  lake env lean -j 1 -M 7500 "$root/lean/RepeatedDigitPattern.lean"
) | tee "$log"

python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "CurioSAI.RepeatedPrimes.repeated_failures_sparse",
    "CurioSAI.RepeatedDigits.factorization_eq_high_count",
    "CurioSAI.RepeatedDigits.factorization_eq_one_of_one_high",
    "CurioSAI.RepeatedDigits.strict_high_words_card",
}
reports = Path(sys.argv[1]).read_text()
for theorem in sorted(expected):
    name = re.escape(theorem)
    if re.search(rf"'{name}' does not depend on any axioms", reports):
        continue
    report = re.search(rf"'{name}' depends on axioms: \[(.*?)\]", reports, re.S)
    if report is None:
        raise SystemExit(f"Missing axiom report for {theorem}")
    axioms = {item.strip() for item in report[1].split(",")}
    if axioms - allowed:
        raise SystemExit(f"Unexpected axioms for {theorem}: {sorted(axioms - allowed)}")
print(f"Verified {len(expected)} theorems with the standard Lean axioms.")
PY
