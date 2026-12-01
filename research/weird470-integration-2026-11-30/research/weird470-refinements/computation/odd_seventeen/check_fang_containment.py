#!/usr/bin/env python3
"""Exact arithmetic for the comparison with Fang's Theorem 1.2.

Mathematical premise: writing S=sigma(m), delta=3*S-4*m>=1,
primitivity gives 3**(a-1)*delta<S. Hence excess<S and n<3*S*m.
The script only checks the numerical endpoints of that algebraic inference.
It does not replace the Lean certificate or the proof of the premise.
"""
from pathlib import Path
import json

B = 7743524375140
DEN = 129140162
NUM = 172186884
max_sigma = (NUM * (B - 1) - 1) // DEN
n_strict_upper = 3 * max_sigma * (B - 1)
assert max_sigma < 10**14
assert n_strict_upper < 10**28
record = {
    "source": "https://arxiv.org/pdf/2207.12906",
    "source_theorem": "1.2",
    "fang_n_strict_upper": 10**28,
    "fang_excess_strict_upper": 10**14,
    "cofactor_strict_upper": B,
    "sigma_max_from_window": max_sigma,
    "n_strict_upper_from_primitivity": n_strict_upper,
    "excess_strict_upper_from_primitivity": max_sigma,
    "contained_in_fang_region": True,
    "scope": "The weird-exclusion consequence is already implied by Fang 1.2; "
             "the PAN classification and its sharp cofactor minimum are distinct statements.",
}
Path(__file__).with_name("fang_region_containment.json").write_text(
    json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2))
