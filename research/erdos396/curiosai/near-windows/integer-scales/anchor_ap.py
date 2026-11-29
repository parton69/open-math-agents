"""Outward bounds for the anchored 64-term deficit theorem on one progression."""

from fractions import Fraction
from math import lcm


def log_upper(ratio, terms=20):
    z = (ratio - 1) / (ratio + 1)
    series = sum(2 * z ** (2 * t + 1) / (2 * t + 1) for t in range(terms))
    return series + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))


def dickman_grids(limit, grid=8192, scale=2**384):
    lo = [scale] * (grid + 1)
    hi = [scale] * (grid + 1)
    low_window = (grid - 1) * scale
    high_window = grid * scale
    for i in range(grid + 1, limit * grid + 1):
        lo.append(low_window // (i - 1))
        hi.append((high_window + i - 1) // i)
        low_window += lo[i] - lo[i - grid + 1]
        high_window += hi[i] - hi[i - grid]
    return lo, hi


H, v = 64, 10
L = lcm(*range(1, H))
grid, scale, last = 8192, 2**384, 75
rho_low, rho_high = dickman_grids(v, grid, scale)
rho_v = Fraction(rho_low[v * grid], scale)
tail = Fraction(2, (last + 1) * 2**last)
lambda_upper = tail + sum(Fraction(1, 2 ** (j - 1)) * log_upper(Fraction(j + 1, j))
                          for j in range(1, last + 1))

# On S_v the own-row mean C is the Palm integral w(alpha) rho(v(1-alpha)) dalpha/alpha.
own_upper = tail
for j in range(v, last + 1):
    left, right = Fraction(1, j + 1), Fraction(1, j)
    for m in range(16):
        a = left + m * (right - left) / 16
        b = left + (m + 1) * (right - left) / 16
        index = int(v * (1 - b) * grid)
        own_upper += (Fraction(rho_high[index], scale * 2 ** (j - 1))
                      * log_upper(b / a))

lower = ((H - (H - 1) * lambda_upper) * rho_v - own_upper) / (H * L)
assert lower > Fraction(1, 2**139)
print("lcm(1,...,63)", L)
print("lambda upper %.15g; rho(10) lower %.15g" % (lambda_upper, rho_v))
print("E[S10 C] upper %.15g; ordinary density lower %.15g" % (own_upper, lower))
