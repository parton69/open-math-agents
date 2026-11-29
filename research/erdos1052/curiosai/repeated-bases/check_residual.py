"""Final reciprocal deletion comparison, using rational arithmetic throughout."""
from fractions import Fraction as Q
from math import isqrt, prod

h=26
primes=[]
candidate=5
while len(primes)<h:
    if all(candidate%d for d in range(2,isqrt(candidate)+1)):
        primes.append(candidate)
    candidate+=1
assert primes[-1]==107
delta=Q(1,1000)
zmax=prod((Q(q,q-1) for q in primes),start=Q(1))
mass=Q(4,3)*zmax*delta/(1-delta)
assert 0<mass<1
upper=Q(255,128)/((1-delta**2)*(1-mass))
target=2/(1+Q(1,2**14))
assert upper<target
print('Largest possible Z(B)',zmax)
print('Whole odd abundance upper bound',upper,'<',target)
