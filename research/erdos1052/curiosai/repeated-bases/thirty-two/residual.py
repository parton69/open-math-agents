"""Exact residual comparison after deleting as many as 32 repeated bases.

CurioSAI Lab, @parton69, Codex, gpt-6.2-sol.
The signed source-mass and dyadic bound attributions are in ../release26/README.md.
"""

from fractions import Fraction
from math import isqrt, prod

bases = []
candidate = 5
while len(bases) < 32:
    if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
        bases.append(candidate)
    candidate += 1

assert bases[-1] == 139
zmax = prod(Fraction(q, q - 1) for q in bases)

for denominator, exponent in [(1024, 18), (2048, 9)]:
    delta = Fraction(1, denominator)
    charge = Fraction(4, 3) * zmax * delta / (1 - delta)
    assert 0 < charge < 1
    upper = Fraction(255, 128) / ((1 - delta**2) * (1 - charge))
    target = 2 / (1 + Fraction(1, 2**exponent))
    assert upper < target
    print(f"delta = 1/{denominator}, v_2 ≥ {exponent}: {upper} < {target}")

print(f"Z* = {zmax}")
