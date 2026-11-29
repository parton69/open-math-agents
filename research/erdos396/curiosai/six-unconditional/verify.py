"""Reproduce all twelve quadratic identities, derivative data and density weights."""
from fractions import Fraction as F
from math import comb,gcd,isqrt,log,prod
import json
from pathlib import Path
def trim(a):
    while a and not a[-1]: a.pop()
    return a
def add(a,b):
    s=[0]*max(len(a),len(b))
    for h in (a,b):
        for i,c in enumerate(h):s[i]+=c
    return trim(s)
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):v[i+j]+=c*d
    return trim(v)
def scale(a,c):return trim([x*c for x in a])
def divide(a,b):
    assert all(c%b==0 for c in a)
    return [c//b for c in a]
def remainder(a,b):
    v=list(map(F,a))
    while len(v)>=len(b):
        v=add(v,[0]*(len(v)-len(b))+scale(b,-v[-1]/b[-1]))
    return v
def main():
    factors=json.loads(Path(__file__).with_name('factors.json').read_text())
    k=[7046561,19404000]
    x=divide(add(mul(k,k),[-1123621]),-2100)
    N=divide(add(mul(x,x),[-11881]),9240)
    for i in range(6):
        g,h=(r['coefficients'] for r in factors if r['shift']==i)
        raw=mul(g,h)
        c=N[-1]//raw[-1]
        assert add(N,[-i])==scale(raw,c)
    types=[]
    for r in factors:
        g=r['coefficients'];c,b,a=g;disc=b*b-4*a*c
        assert a>0 and disc>0 and isqrt(disc)**2!=disc and gcd(*g)==1
        rr=[remainder([N[j]*comb(j,h) for j in range(h,5)],g) for h in range(1,5)]
        assert all(rr)
        orders=tuple(h for h,v in enumerate(rr,1) if len(v)==2)
        types.append(orders)
        print('shift',r['shift'],'discriminant',disc,'irrational divided derivatives',orders)
    assert types.count((1,3))==8 and types.count((1,2,3))==4
    bands=[(F(1,2),F(4,7)),(F(4,7),F(2,3)),(F(2,3),F(3,4)),(F(3,4),F(4,5)),(F(4,5),F(1))]
    # The last neglected term and tail beyond b=128 are below 2^-128.
    mass=12*sum(2.**(-d)*log((d+2)/(d+1)) for d in range(7,129))
    for a,b in bands:
        u=(a+b)/2
        d=int(4/u-1);r=int(u/(1-u));free=set(range(r+1,d+1))
        weight=sum(F(1,2**len(set(s)|free)) for s in types)
        print('band',a,b,'weight',weight)
        mass+=float(weight)*log(float(b/a))
    eta=1-mass
    high_loss=24/244 # Martin's inequality (7), delta=1/245
    print('small-prime lower density',eta,'remaining after large primes',eta-high_loss)
    assert eta>0.11128 and eta-high_loss>0.0129
if __name__=='__main__':main()
