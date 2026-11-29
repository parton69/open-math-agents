"""Rational certificate for extra powers on a quarter of the neighbor."""

from fractions import Fraction
from math import comb, factorial


def log_upper(ratio, depth=14):
    z = (ratio - 1) / (ratio + 1)
    partial = sum(2 * z**(2*i + 1) / (2*i + 1) for i in range(depth))
    return partial + 2 * z**(2*depth + 1) / ((2*depth + 1) * (1 - z*z))


def rho_grid(limit, grid=10000, scale=2**512):
    lower = [scale] * (grid + 1)
    partial = (grid - 1) * scale
    for i in range(grid + 1, limit * grid + 1):
        lower.append(partial // (i - 1))
        partial += lower[i] - lower[i-grid+1]
    return lambda arg: Fraction(lower[int(grid * arg)], scale)


end = 70
rho = rho_grid(25)
mu4 = sum(log_upper(Fraction(j+1, j)) / 2**(j-1) for j in range(4, end+1))
mu4 += Fraction(2, (end + 1) * 2**end)
extra = sum((j-1) * log_upper(Fraction(j+1, j)) / 2**(j-1)
            for j in range(15, end+1))
extra += Fraction(2, 2**end)
own = Fraction(25 * 26, 2**24)
diagonal = Fraction(5 * 20, 2**19)
low, high = Fraction(499, 10000), Fraction(4999, 100000)
M = ((high - low) / high)**5 / factorial(5)
cutoff = 4 * (1 - 5 * low)
assert cutoff == Fraction(1501, 500)
assert 5*high + Fraction(1,4) < Fraction(1,2)
assert 5*low > Fraction(249,1000)
gap = rho(cutoff) - mu4 - extra - diagonal - own
density = rho(25) * M * gap / comb(20, 5)
assert gap > 0
exponent = next(k for k in range(1, 500) if density > Fraction(1, 2**k))
assert density > Fraction(1, 2**208)
for label, value in (("rho(3.002)", rho(cutoff)), ("mu4", mu4), ("extra marks", extra),
                     ("five coincidences", diagonal), ("anchor tail", own), ("margin", gap),
                     ("density", density)):
    print(label, f"{float(value):.14g}")
print("strict dyadic power", exponent)
