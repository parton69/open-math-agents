"""Rigorous lower bounds on both finite-sieve constants, using rational intervals."""

from fractions import Fraction as F
from functools import cache


SCALE = 10**15
TERMS = 20
BANDS = 50


def floor_units(value):
    return F((value * SCALE).__floor__(), SCALE)


def ceil_units(value):
    return F((value * SCALE).__ceil__(), SCALE)


@cache
def log_interval(ratio):
    assert 1 <= ratio <= 2
    z = (ratio - 1) / (ratio + 1)
    # log(x) = 2 atanh(z). The first omitted term has exponent 2*TERMS+1.
    low = 2 * sum(z ** (2*k+1) / (2*k+1) for k in range(TERMS))
    high = low + 2 * z**(2*TERMS+1) / ((2*TERMS+1) * (1-z*z))
    return floor_units(low), ceil_units(high)


@cache
def mass(t, shifts):
    if t == 0:
        return F(0), F(0)
    lo = F(0)
    hi = F(1, 2**(BANDS-1) * BANDS)
    for j in range(1, BANDS+1):
        lower = F(1, j+1)
        upper = min(t, F(1, j))
        if upper <= lower:
            continue
        left, right = log_interval(upper / lower)
        weight = F(1, 2**(j-1))
        lo += weight * left
        hi += weight * right
    return floor_units(shifts * lo), ceil_units(shifts * hi)


def four_lower(grid):
    assert grid % 6 == 0
    lower = 1 - mass(F(503, 1000), 4)[1]
    for k in range(1, grid//3+1):
        u, v = F(k-1, grid), F(k, grid)
        cap = min(F(1, 2), 1-2*v)
        previous_hi = mass(u, 4)[1]
        here_lo, here_hi = mass(v, 4)
        cap_lo = mass(cap, 4)[0]
        assert here_hi < 1
        lower += (1-here_hi) * max(0, cap_lo-here_hi) * max(0, here_lo-previous_hi)
    return floor_units(lower)


def eighteen_lower():
    lo, hi = mass(F(8,25), 18)
    # Factorized polynomial, all three factors positive here.
    assert F(3,2) < lo < hi < 2
    return floor_units((2-hi) * (lo*lo-3*hi+6)/12)


if __name__ == "__main__":
    four = four_lower(600)
    eighteen = eighteen_lower()
    print("four lower limit at exponent 503/1000 >=", four, float(four))
    print("eighteen mass interval at exponent 8/25 =", mass(F(8,25),18))
    print("eighteen lower limit at exponent 8/25 >=", eighteen, float(eighteen))
    assert four > F(1, 100)
    assert eighteen > F(1, 200)
