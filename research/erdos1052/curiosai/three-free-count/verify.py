"""Check a complete disjoint family of rational supply-price certificates.

Uses only Python's standard library. The input's floating-point fields are ignored.
"""
import argparse
from fractions import Fraction as F
from functools import cache
import heapq
import json
from math import isqrt, prod
from pathlib import Path
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument("count", type=int)
parser.add_argument("--ceiling", type=int, default=150000)
parser.add_argument("--budgets", default="5,7,13,19,31,37,11,43,61,67,73,79,97,103,109,17,127")
parser.add_argument("--tree", type=Path)
args = parser.parse_args()
B,T = args.count,args.ceiling
choices = tuple(map(int,args.budgets.split(",")))
tree = args.tree or Path(__file__).with_name(f"tree-{B}.jsonl")
def h(p):
    return 1 if p%3==1 else 2
def sieve(n):
    marks=bytearray([1])*(n+1)
    marks[:2]=bytes(2)
    for d in range(2,isqrt(n)+1):
        if marks[d]:
            marks[d*d::d]=bytes(1+(n-d*d)//d)
    return [p for p in range(5,n+1) if marks[p]]
prime_pool=sieve(T)
ps=[p for p in prime_pool if p**h(p)<=T]
assert len(ps)>B+2 and len(set(choices))==len(choices) and set(choices)<=set(ps)
assert B>0 and B%2==0
@cache
def raw(p, high):
    return F(p**(h(p)*(1+high))+1,p**(h(p)*(1+high)))
@cache
def supplied(p,high):
    successor=p**(h(p)*(1+high))+1
    found=[]
    for q in choices:
        exponent=0
        while successor%q==0:
            successor//=q
            exponent+=1
        if exponent:
            found.append((q,exponent))
    return tuple(found)
def as_decimal_ceiling(x,digits):
    scale=10**digits
    n=(x.numerator*scale+x.denominator-1)//x.denominator
    return f"{n//scale}.{n%scale:0{digits}d}"
leaves=[json.loads(s) for s in tree.read_text().splitlines()]
patterns=[x['mask'] for x in leaves]
for i,pattern in enumerate(patterns):
    assert len(pattern)==len(choices) and set(pattern)<=set('01-')
    # Two cubes are disjoint iff at some specified bit their prescriptions disagree.
    assert all(any({a,b}=={'0','1'} for a,b in zip(pattern,previous)) for previous in patterns[:i])
assert sum(2**pat.count('-') for pat in patterns)==2**len(choices)
base=10**12
dyadic=F(2**125+1,2**125)
extra=[p for p in prime_pool if p%3==2 and p*p>T]
square_tail=F(prod(p*p+1 for p in extra),prod(p*p for p in extra))*F(T+1,T)
simple=all(leaf.get("simple",False) for leaf in leaves)
assert all(bool(leaf.get("simple"))==simple for leaf in leaves)
beg=time.monotonic()
worst=F(0)
for leaf in leaves:
    status=dict(zip(choices,leaf['mask']))
    units={int(q):v for q,v in leaf['prices'].items()}
    assert set(units)=={q for q in choices if status[q]=='0'}
    assert all(type(v) is int and v>=0 for v in units.values())
    prices={q:F(base+v,base) for q,v in units.items() if v}
    bounds=[]
    fallback={}
    for p in ps:
        low=status.get(p)=='0'
        high=int(status.get(p)=='1')
        discounted=raw(p,high)
        for q,e in supplied(p,high):
            if q in prices:
                discounted/=prices[q]**e
        large=F(1) if low else raw(p,high+1)
        bounds.append(max(discounted,large))
        fallback[p]=large
    correction=prod((price**h(q) for q,price in prices.items()),start=F(1))
    if 'conflicts' in leaf:
        t=F(base+leaf['slot'],base)
        assert t>=F(T+2,T+1)
        if simple:
            beta={}
            for p,weight in zip(ps,bounds):
                simple_possible=(h(p)==1 and status.get(p)!='1')
                beta[p]=max(fallback[p],weight/t if simple_possible else weight)
            allowances={p:value/fallback[p] for p,value in beta.items()}
        else:
            beta={p:max(F(1),weight/t) for p,weight in zip(ps,bounds)}
            allowances={p:value/max(F(1),fallback[p]/t) for p,value in beta.items()}
        all_prices=[]
        for vertices,v in leaf['conflicts']:
            assert len(set(vertices))==len(vertices) and all(p in beta for p in vertices)
            assert type(v) is int and v>0
            # Reconstruct a prime whose budget is exceeded if every vertex is minimal.
            legitimate=False
            for q in set(vertices)|set(units):
                cap=h(q)*(1+(status.get(q)=='1'))
                power=q**(cap+1)
                residue=1
                for p in vertices:
                    minimum=h(p)*(1+(status.get(p)=='1'))
                    residue=(residue*(pow(p,minimum,power)+1))%power
                if residue==0:
                    legitimate=True
                    break
            assert legitimate,vertices
            edgeprice=F(base+v,base)
            for p in vertices:allowances[p]/=edgeprice
            all_prices.append(edgeprice)
        assert all(value>=1 for value in allowances.values()),min(allowances.items(),key=lambda pair:pair[1])
        bonus=F(prod(x.numerator for x in beta.values()),prod(x.denominator for x in beta.values()))
        savings=F(prod(x.numerator for x in all_prices),prod(x.denominator for x in all_prices))
        top=t**B*bonus/savings*(square_tail if simple else F(1))
    else:
        largest=heapq.nlargest(B,bounds)
        assert largest[-1]>=F(T+2,T+1)
        top=F(prod(x.numerator for x in largest),prod(x.denominator for x in largest))
    upper=dyadic*correction*top
    assert upper<2,leaf['mask']
    worst=max(worst,upper)
smallest=sorted(p**h(p) for p in ps)[:B+2]
assert len(smallest)==B+2 and smallest[-1]<=T
minimum=2**(B+2)*prod(smallest)
if simple:
    simple_list=[p for p in prime_pool if p%3==1][:B+1]
    assert len(simple_list)==B+1
    # Accounting for the additional odd factor via 5 alone is conservative.
    minimum=max(minimum, 2**(B+2)*prod(simple_list)*5)
    print(f"At least {B+1} distinct odd primes occur to exponent one.")
lo,hi=0,minimum.bit_length()
while hi-lo>1:
    mid=(hi+lo)//2
    if 10**mid<minimum:lo=mid
    else:hi=mid
hypothesis="simple-prime count" if simple else "odd-prime count"
print(f"All {len(leaves)} disjoint leaves verified exactly. For {hypothesis}≤{B}, abundance ≤{as_decimal_ceiling(worst,12)} < 2.")
print(f"Hence b≥{B+2}, a≥{B+2}, n>10^{lo}, using {len(ps)} primes and x≤{T}. Elapsed {time.monotonic()-beg:.3f}s.")
