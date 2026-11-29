"""Independent rational replay of the 201 branch endpoints embedded in the Lean source."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod
from pathlib import Path
import json

data = json.loads(Path(__file__).with_name('short-labels.json').read_text())

@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

@cache
def factors(n):
    if n == 1: return frozenset()
    q = next((d for d in range(2,isqrt(n)+1) if n % d == 0), n)
    return frozenset({q}) | factors(n//q)

caps = {}
for p,u,v,stop in data['path_caps']:
    caps[int(p)] = (Q(int(u),int(v)), int(stop))
assert len(caps) == 14
def generic(q): return Q(q+1,q-1)
for p,(cap,stop) in caps.items():
    cand = [(6*j+2)*p-1 for j in range(stop+1)]
    bound = max(1,generic(cand[-1]),*(caps.get(q,(generic(q),0))[0] for q in cand[:-1] if prime(q)))
    assert cap >= (1+Q(1,p))*bound, (p,cap,bound)

table = {tuple(B):K for B,K in data['prefix_and_cutoff']}
assert len(table) == 201
seen = set()
def children(B):
    seen.add(B)
    k = table[B]
    for q in range(B[-1]+1 if B else 5,k):
        if prime(q):
            assert len(B)<6
            children((*B,q))
children(())
assert seen == set(table)
best, prefix = Q(0), ()
for B,K in table.items():
    S = {2,*B}
    m = [u for u in range(1,1025,3) if factors(u)<=S]
    low = sum((Q(1,u) for u in m),Q(0))
    source = prod(Q(p,p-1) for p in B) + Q(1,3)*prod(Q(p,p-1 if p%3==1 else p+1) for p in B)
    residual = source*Q(K,K-1)**(6-len(B))-low
    assert 0 <= residual < 1
    roots = [2*u-1 for u in m if prime(2*u-1) and 2*u-1 not in B]
    head = prod(caps.get(p,(generic(p),0))[0] for p in roots)
    repeat = prod(1+Q(1,p*p) for p in B)*(1+Q(1,K*K))**(6-len(B))
    upper = head*repeat/(1-residual)
    assert upper<=Q(255,128), (B,K,float(upper))
    if upper>best: best,prefix=upper,B
print(f'{len(caps)} certified path caps and {len(table)} complete, connected branch bounds. Largest bound {float(best):.15f} with forced primes {prefix}; threshold {float(Q(255,128)):.12f}.')
