"""Exact rational lower bounds for complete adjacent divisibility."""

from fractions import Fraction


def log_upper(ratio, terms=16):
    z = (ratio - 1) / (ratio + 1)
    partial = sum(2 * z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    return partial + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))


def dickman_lower(limit, grid=5000, unit=2**400):
    lower = [unit] * (grid + 1)
    active = (grid - 1) * unit
    for i in range(grid + 1, limit * grid + 1):
        lower.append(active // (i - 1))
        active += lower[i] - lower[i - grid + 1]
    return lambda index: Fraction(lower[int(grid * index)], unit)


last_band = 64
mu = sum(log_upper(Fraction(j + 1, j)) / 2 ** (j - 1) for j in range(3, last_band + 1))
mu += Fraction(2, (last_band + 1) * 2**last_band)
rho = dickman_lower(32)
smooth = rho(Fraction(63, 25))
weight = Fraction(1, 2) * Fraction(3, 83)**2
coincidences = Fraction(1, 1024)
max_weight = 66

assert smooth > Fraction(1, 8)
assert mu < Fraction(3, 25)
assert 2 * Fraction(83, 1000) + Fraction(1, 3) < Fraction(1, 2)
margin13 = smooth - mu - coincidences - Fraction(14, 2**12)
peeled = rho(13) * weight * margin13 / max_weight
simple = rho(32) * (weight * (smooth - mu - coincidences) / max_weight - Fraction(33, 2**31))
assert margin13 > Fraction(1, 1000)
assert peeled > 0 and simple > 0

for name, num in (("rho(63/25) lower", smooth), ("mu_3 upper", mu),
                  ("rho(13) lower", rho(13)), ("weighted margin at 13", margin13),
                  ("adjacent density at 13", peeled), ("adjacent density at 32", simple)):
    print(f"{name:25} {float(num):.15g}")
for name, value in (("13", peeled), ("32", simple)):
    exponent = next(e for e in range(1, 400) if value > Fraction(1, 2**e))
    print(f"strict density bound for v={name}: 2^(-{exponent})")
