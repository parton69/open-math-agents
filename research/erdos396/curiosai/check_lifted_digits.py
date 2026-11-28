"""Check the exact derivative slopes and the estimated lower density."""
from math import log
from sympy import Poly, Rational, Symbol, factor_list, gcd

s = Symbol("s")
t = (73*s**2-7093)/180
denominator = 3627970560000
P = Poly(denominator*((t**2-109)**2-144)/3456, s, domain="QQ")
assert P.degree() == 8
types = {"centered": 0, "shifted": 0, "quartic": 0}
for shift in range(4):
    for factor, multiplicity in factor_list(P-denominator*shift)[1]:
        assert multiplicity == 1
        kind = ("quartic" if factor.degree() == 4 else
                "shifted" if factor.nth(1) else "centered")
        types[kind] += 1
        good_orders = []
        for order in range(1,9):
            derivative = P.diff((0,order)) % factor
            assert derivative != 0
            if kind == "quartic":
                if derivative.degree() == 2 and derivative.nth(1) == 0:
                    good_orders.append(order)
            elif derivative.degree() == 1:
                good_orders.append(order)
        expected = {"quartic":[2,4,6],"shifted":list(range(1,8)),
                    "centered":[1,3,5,7]}[kind]
        assert good_orders == expected, (factor, good_orders, expected)
        print(shift, factor.as_expr(), kind, good_orders)
assert types == {"centered":8, "shifted":4, "quartic":2}
S7 = sum(2**-d*log((d+2)/(d+1)) for d in range(7,100))
weights = [(14/256,2), (14/128,4/3), (14/64,9/8),
           (14/32,16/15), (25/32,5/4)]
lower = 1-14*S7-sum(w*log(r) for w,r in weights)
print(types, "S7", S7, "lower density", lower)
