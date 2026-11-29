"""Outward rational bounds for near-complete adjacent and three-term windows."""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "medium-sieve"))
from certify import SCALE, ceil_units, floor_units, log_interval, mass


def triple_upper(grid):
    bounds = [mass(F(i,grid),1) for i in range(grid+1)]
    increments = [int((bounds[i+1][1]-bounds[i][0])*SCALE) for i in range(grid)]
    cumulative = [int(hi*SCALE) for _,hi in bounds]
    numerator = sum(w * sum(increments[j]*cumulative[grid-i-j] for j in range(grid-i))
                    for i,w in enumerate(increments))
    return ceil_units(F(numerator, 6 * SCALE**3))


def giant_medium_upper(grid):
    assert grid % 2 == 0
    total = F(0)
    for j in range(grid // 2):
        w = mass(F(j+1,grid),1)[1] - mass(F(j,grid),1)[0]
        total += w * log_interval(2*(1-F(j,grid)))[1]
    return ceil_units(total)


if __name__ == "__main__":
    g = F(125527394897,1099511627776)
    l_lo,l_hi = mass(F(1),1)
    log2_lo,log2_hi = log_interval(F(2))
    s_lo,s_hi = 1-log2_hi, 1-log2_lo
    two_gov_upper = s_hi*s_hi
    pair_lower = floor_units((g+1-l_hi-two_gov_upper)/2)
    triple = triple_upper(600)
    d_lower = l_lo-1+g-triple
    heavy = log_interval(F(3,2))[0]**2/2
    two_gov_refined = s_hi*s_hi - (s_lo-F(1,4))*heavy
    medium = l_hi-log2_lo
    positive_increment = g-two_gov_refined+d_lower-medium**2
    triple_lower = floor_units((positive_increment-3*(l_hi-1))/9)
    pair_refined = floor_units((g+1-l_hi-two_gov_refined)/2)
    giant_medium = giant_medium_upper(1200)
    double_heavy = (medium**2 + 2*giant_medium)/3
    improvement = g-two_gov_refined+d_lower-double_heavy
    densities = {h: floor_units((improvement-h*(l_hi-1))/h**2) for h in (2,3,4)}
    print("one-site medium marked count times giant indicator upper", giant_medium, float(giant_medium))
    print("two-site D overlap upper", float(ceil_units(double_heavy)))
    print("adjacent refined spacing lower",pair_refined,float(pair_refined))
    print("variation lower", float(floor_units(improvement)))
    print("density bounds from variation", {h: float(c) for h,c in densities.items()})
    assert densities[4]>F(1,20000)
    print("single-site third factorial moment divided by six, upper",triple,float(triple))
    print("two-site refined governor overlap upper",float(ceil_units(two_gov_refined)))
    print("single-site count >=2, lower",float(floor_units(d_lower)))
    print("adjacent one-missing-prime lower natural density",pair_lower,float(pair_lower))
    print("triple two-missing-prime lower natural density",triple_lower,float(triple_lower))
    assert pair_lower>F(21,10000)
    assert triple_lower>F(1,20000)
