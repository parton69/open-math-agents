"""Outward lower Dickman check for a cofinite family of third shifts."""

from collections import deque
from fractions import Fraction


grid, unit = 4096, 2**1536
window = deque([unit] * (grid - 1))
active = (grid - 1) * unit
for i in range(grid + 1, 88 * grid + 1):
    lower = active // (i - 1)
    old = window.popleft()
    window.append(lower)
    active += lower - old

rho88 = Fraction(lower, unit)
delta = Fraction(1, 2**78)
assert rho88 > Fraction(1, 2**650)
assert Fraction(89, 2**87) <= delta/4
assert delta * rho88 / 4 > Fraction(1, 2**730)
assert 4 / (delta * rho88) < 2**730
print(f"rho(88) lower {float(rho88):.14g}")
print("Uniform upper density above 2^(-730), exceptional count below 2^730.")
