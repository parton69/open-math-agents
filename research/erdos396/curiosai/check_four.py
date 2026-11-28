"""Independent finite divisibility audit for the four shifts on Land's family.

Trial-factor the eight linear factors. Crosscheck Legendre valuations with
base-p carry counts, without constructing huge binomial coefficients.
"""
import argparse
import json
from collections import Counter
from math import isqrt, prod

def primes(n):
    table = bytearray(b'\x01')*(n+1)
    for p in range(2, isqrt(n)+1):
        if table[p]:
            table[p*p::p] = b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if table[p]]

def segment(first, count, step, ps):
    vals = [first+step*j for j in range(count)]
    fac = [Counter() for _ in vals]
    for p in ps:
        if step%p:
            js = range((-first*pow(step,-1,p))%p, count, p)
        elif first%p==0:
            js = range(count)
        else:
            continue
        for j in js:
            while vals[j]%p==0:
                fac[j][p] += 1
                vals[j] //= p
    for j,v in enumerate(vals):
        if v>1:
            fac[j][v] += 1
        assert prod(p**e for p,e in fac[j].items()) == first+step*j
    return fac

def capacity(n,p):
    a,b = n,2*n
    leg = 0
    while b:
        a//=p
        b//=p
        leg+=b-2*a
    carry=0
    total=0
    while n:
        n,d = divmod(n,p)
        carry=(2*d+carry)//p
        total+=carry
    assert leg==total
    return leg

def run(t0,count):
    roots = [1,29,41,379]
    offsets = [(r*r-1)//840 for r in roots]
    x0=840*t0+391
    ps=primes(isqrt(x0+840*(count-1)+max(roots)))
    facts={s:segment(x0-s,count,840,ps) for r in roots for s in [r,-r]}
    success=[0]*len(roots)
    firsts=[None]*len(roots)
    inequalities=0
    for j in range(count):
        x=x0+840*j
        n=(x*x-1)//840
        f=Counter()
        caps={}
        for a,(r,i) in enumerate(zip(roots,offsets)):
            d=facts[r][j]+facts[-r][j]
            d.subtract({2:3,3:1,5:1,7:1})
            assert min(d.values())>=0
            assert prod(p**e for p,e in d.items())==n-i
            f+=d
            for p in d:
                if p not in caps:
                    caps[p]=capacity(n,p)
                    inequalities+=1
            if all(caps[p]>=e for p,e in f.items()):
                success[a]+=1
                if firsts[a] is None:
                    firsts[a]={'t':t0+j,'N':n,'demand':dict(f),'supply':{p:caps[p] for p in f}}
    print(json.dumps(dict(start=t0,count=count,offsets=offsets,success=success,first=firsts,
                          legendre_carry_crosschecks=inequalities),sort_keys=True))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('start',type=int)
    parser.add_argument('count',type=int)
    args=parser.parse_args()
    run(args.start,args.count)
