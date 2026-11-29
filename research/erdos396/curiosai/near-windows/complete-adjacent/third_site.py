"""Exact bounds for a fully paid pair and four deficient primes at a third site."""

from fractions import Fraction
from math import comb, factorial


def log_upper(ratio, depth=16):
    z = (ratio-1)/(ratio+1)
    series = sum(2*z**(2*k+1)/(2*k+1) for k in range(depth))
    return series + 2*z**(2*depth+1)/((2*depth+1)*(1-z*z))


def rho_grid(limit, grid=10000, unit=2**384):
    lower = [unit] * (grid+1)
    window = (grid-1)*unit
    for i in range(grid+1, limit*grid+1):
        lower.append(window//(i-1))
        window += lower[i]-lower[i-grid+1]
    return lambda x: Fraction(lower[int(x*grid)], unit)


rho = rho_grid(17)
end = 70
tail = Fraction(2, (end+1)*2**end)
logs = {j: log_upper(Fraction(j+1,j)) for j in range(3,end+1)}
mu = tail + sum(logs[j]/2**(j-1) for j in range(3,end+1))
third = tail + sum((logs[j]-Fraction(4,j*(j+1)))/2**(j-1) for j in range(4,end+1))
low, high = Fraction(416,10000), Fraction(4166,100000)
M = ((high-low)/high)**4/factorial(4)
assert 4*high + Fraction(1,3) < Fraction(1,2)
assert 4*high + Fraction(1,4) < Fraction(1,2)
s = 3*(1-4*low)
assert s == Fraction(1563,625)
margin = rho(s)-mu-Fraction(4,2**23)-Fraction(18,2**16)-third
density = rho(17)*M*margin/comb(24,4)
assert margin > Fraction(1,4000)
assert density > Fraction(1, 2**144)
exponent = next(k for k in range(1,400) if density>Fraction(1,2**k))
for label,value in (("rho(2.5008)",rho(s)),("mu3",mu),("third mark cost",third),
                    ("margin",margin),("three-row density",density)):
    print(label,f"{float(value):.15g}")
print("strict density power",exponent)
