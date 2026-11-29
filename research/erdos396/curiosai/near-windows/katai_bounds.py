"""Exact outward bounds for the Katai applications. Standard Python only."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

seven = run_path(str(Path(__file__).with_name("seven.py")))
fl, ce, mass = (seven[k] for k in ("fl", "ce", "mass"))
log_interval, sums = (seven[k] for k in ("log_interval", "sums"))
q_lo, q_hi = log_interval(F(2))
la_lo, la_hi = mass(F(1), 1)
mu_lo, mu_hi = mass(F(1, 2), 1)
g = F(125527394897,1099511627776)
d = la_lo-1+g-seven["third_upper"](600)
v, _ = seven["precise_integrals"]()
b_lo, b_hi = log_interval(F(25, 21))
_, vc, _ = sums(F(21, 50), F(1, 2), F(1))
slack = b_lo**2/20-b_hi*vc/5-b_hi**4/10
variation = fl(la_lo-F(4,5)+F(4,5)*(g+d)-q_hi/5-F(2,5)*v
               +F(3,5)*q_lo*(1-q_hi)-F(3,5)*mu_hi**2-F(4,5)*q_hi*mu_hi+slack)
print("positive variation lower", variation, float(variation))
for h in range(2,9):
    lower = fl((variation-h*(la_hi-1))/h**2)
    assert lower > 0
    print("H", h, "density lower", lower, float(lower))


def dickman_lower(u, grid=2048):
    # Right-endpoint sum in j*rho(j/h)>=sum_{i=j-h+1}^j rho(i/h).
    scale = 2**256
    row = [scale]*(grid+1)
    acc = (grid-1)*scale
    for j in range(grid+1,u*grid+1):
        row.append(acc//(j-1))
        acc += row[j]-row[j-grid+1]
    return F(row[-1], scale)


# For u=8 and two selected bad divisors, z denotes eight times the total
# log mass of the remaining small prime factors. On a smooth row z>=6.
# The polynomial (2*z-1)^2/121 majorizes the indicator there. The
# unconstrained Poisson-log-mass moments are E z=1, E z²=3/2.
# The greatest gain uses (10*z-9)^2/2601 with expectation 51/2601.
u = 8
_, mu8 = mass(F(1,u),1)
qcost = mu8**2*F(51,5202)
rho8 = dickman_lower(u)
v = 40
err = F(4*v, 2**v)
gap = fl(rho8-qcost-err)
print("rho(8) lower", fl(rho8), float(fl(rho8)))
print("bad double upper", ce(qcost), float(ce(qcost)))
print("conditional gap after first-row failure", gap, float(gap))
assert gap > F(1,2**29)
# Use the same monotone recurrence for rho(40), with enough precision
# to resolve its size. This sharpens the elementary 80^-80 bound.
rho40 = dickman_lower(40)
rho40_lower_bits = 0
while F(1,2**rho40_lower_bits)>rho40:
    rho40_lower_bits += 1
print("rho(40) lower ≥ 2^-", rho40_lower_bits, sep="")
print("one-prime, two smooth rows lower density ≥ 2^-", rho40_lower_bits+29, sep="")
