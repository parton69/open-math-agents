"""Independently verify a postorder prime-support coverage certificate.

Uses exact rational Euler products and path recurrences, with a separate
decimal enclosure for products over large lists. No binary-search choices,
outward-rounding implementation, or prime table from the C++ producer is
accepted as an input. A tag is only a proposed least unexpanded prime index.
"""
from array import array
from functools import lru_cache
from fractions import Fraction as Q
from math import isqrt, prod
from sys import argv, byteorder
from time import monotonic

SCALE = 10**18
CAPACITY = "--capacity" in argv[6:]
H, M, R, denom = map(int, argv[1:5])
LIMIT = 2-Q(1,denom)
T = max(M, R, 500000)
prime = bytearray([1])*(T+1)
prime[0:2] = b'\0\0'
for k in range(2,isqrt(T)+1):
    if prime[k]:
        prime[k*k::k] = bytes((T-k*k)//k+1)
primes = tuple(q for q in range(5,10000) if prime[q])
grid = array('H')
with open(argv[5],'rb') as source:
    grid.frombytes(source.read())
if byteorder != 'little': grid.byteswap()
todo = len(grid)
def upper(x):
    return -(-x.numerator//x.denominator)
def ceil_div(x,y):
    return -(-x//y)
def survivor(p):
    return p>3 and p%6==1 and prime[p]
@lru_cache(maxsize=None)
def global_cap(p):
    """Exact recursion with the analytic (p+1)/(p-1) boundary beyond T."""
    if p>T: return Q(p+1,p-1)
    first=2*p-1
    best=Q(1)
    while first<=T:
        crude=Q(first+1,first-1)
        if crude<=best: break
        if survivor(first): best=max(best,global_cap(first))
        first+=6*p
    else:
        best=max(best,Q(first+1,first-1))
    return Q(p+1,p)*best
small=tuple(p for p in range(7,R+1,6) if prime[p])
def factors(n):
    ps=[]
    for p in range(3,n+1,2):
        if prime[p] and n%p==0: ps.append(p)
    return ps
divisors={p:factors(p+1)for p in small}
children={p:[v for v in range(2*p-1,R+1,6*p) if survivor(v)]for p in small}
@lru_cache(maxsize=None)
def exterior(p):
    t=2*p-1
    while t<=R:t+=6*p
    hi=Q(1)
    while t<=T and Q(t+1,t-1)>hi:
        if survivor(t):hi=max(hi,global_cap(t))
        t+=6*p
    return max(hi,Q(t+1,t-1))
def local_caps(B,K):
    possible=set()
    for p in small:
        if p not in B and all(q>=K or q in B or q in possible for q in divisors[p]):
            possible.add(p)
    ans={}
    for p in reversed(small):
        if p in possible:
            ans[p]=Q(p+1,p)*max([exterior(p)]+[ans[t]for t in children[p] if t in possible])
    return ans
def extend(Y,q):
    out=list(Y)
    for p in Y:
        while p*q<=M:
            p*=q;out.append(p)
    return tuple(out)
dyadic=tuple(2**s for s in range(1,M.bit_length()) if 2**s<=M)
def fixed_bound(B,K,Y,z,signed,rep):
    loc=local_caps(B,min(K,1000))
    # A root with B-smooth label is admissible, unless it belongs to B.
    # Compute its possible simple path upper bound independently at each root.
    guarded=tuple(q for q in B if q<=43) if CAPACITY else ()
    groups={q:[]for q in guarded}
    top=upper(rep*SCALE) if not CAPACITY else upper(SCALE*prod((1+Q(1,q*q)for q in B if q not in groups),start=Q(1)))
    tail=upper((z+signed/3)*SCALE)
    for y in Y:
        if y%3!=2:continue
        tail-=2*SCALE//y
        p=y-1
        if p in B or not survivor(p):continue
        c=loc[p] if p<=R else global_cap(p)
        for q in guarded:
            if y%q==0:
                v=0;t=y
                while t%q==0:t//=q;v+=1
                groups[q].append((v,c));break
        else:
            top=ceil_div(top*c.numerator,c.denominator)
    for q,xs in groups.items():
        # An independent knapsack proof: within each valuation class the
        # optimum takes its largest k caps. Enumerate integer partitions of
        # budgets up to seven over the seven possible positive valuations.
        by_cost=[[Q(1)] for _ in range(8)]
        full=SCALE
        for v,c in xs:
            if v<=7:by_cost[v].append(c)
            full=ceil_div(full*c.numerator,c.denominator)
        table=[Q(1)]*8
        for v in range(1,8):
            caps=sorted(by_cost[v][1:],reverse=True)[:7//v]
            if not caps:continue
            prev=table[:]
            acc=Q(1)
            for k,c in enumerate(caps,1):
                acc*=c
                for e in range(k*v,8):
                    table[e]=max(table[e],acc*prev[e-k*v])
        upper_cap=(1+Q(1,q**8))*Q(full,SCALE)
        for e in range(2,8):
            if q%3==1 or e%2==0:upper_cap=max(upper_cap,table[e]*(1+Q(1,q**e)))
        top=ceil_div(top*upper_cap.numerator,upper_cap.denominator)
    assert 0<=tail<SCALE
    return Q(top,SCALE-tail)
# At most five initial primes are used for guaranteed visible rebates. For
# multiple future primes, bound the positive terms of degree at least two.
peaks=primes[:5]
negative_lower=prod((Q(q-1,q+1)for q in [p for p in primes if p%3==2][:H]),start=Q(1))
@lru_cache(maxsize=None)
def profile(mask):
    C=tuple(q for j,q in enumerate(peaks) if mask&(1<<j))
    ymax=prod((Q(q,q-1)for q in C+primes[5:5+H-len(C)]),start=Q(1))
    positive_upper=prod((Q(q-1,q+1)for q in C if q%3==2),start=Q(1))
    ys=dyadic
    for q in C:ys=extend(ys,q)
    w=[]
    for q in primes:
        if q in C:
            w.append(0);continue
        base= Q(1,q-1) + (positive_upper/(3*(q-1)) if q%3==1 else -negative_lower/(3*(q+1)))
        disc=Q(0)
        for x in ys:
            while x*q<=M:
                x*=q
                if x%3!=2:continue
                p=x-1
                fee=0 if p in C or not survivor(p) else 1-1/global_cap(p)
                disc+=max(Q(0),Q(2,x)-fee)
        w.append(upper(SCALE*(base-disc/ymax)))
    unknown=upper(SCALE*Q(4,3*(primes[-1]-1)))
    # DP is deliberately expressed as selecting integral weights from a
    # heap of the best H candidates at each suffix, not the producer's DP.
    from bisect import insort
    n=len(primes)
    table=[None]*(n+1)
    best=[unknown]*H
    def accumulate():
        ans=[0]
        for w0 in reversed(best):ans.append(ans[-1]+w0)
        return ans
    table[n]=accumulate()
    for i in reversed(range(n)):
        insort(best,w[i]);best.pop(0)
        table[i]=accumulate()
    return table
nodes=0
worst=Q(0)
def visit(B,start,Y,z,sig,rep):
    global todo,nodes,worst
    if todo==0:raise ValueError('truncated tree')
    todo-=1;tag=grid[todo];nodes+=1
    j=H-len(B)
    if j==0:
        if tag!=65535:raise ValueError(('leaf',tag))
        bound=fixed_bound(B,1000,Y,z,sig,rep)
    else:
        if not start<=tag<=len(primes)-j:raise ValueError(('uncovered interval',tag,start,j))
        nextp=primes[tag]
        base=fixed_bound(B,nextp,Y,z,sig,rep)
        v=primes[tag:tag+j]
        add=prod((Q(q,q-1)for q in v),start=Q(1))-1-sum(Q(1,q-1)for q in v)
        mask=sum(1<<i for i,q in enumerate(peaks) if q in B)
        fee=z*(Q(4,3)*add+Q(profile(mask)[tag][j],SCALE))
        if fee>=1:raise ValueError(('infinite bound',B,tag,fee))
        bound=base*prod((1+Q(1,q*q)for q in v),start=Q(1))/(1-fee)
    if bound>=LIMIT:raise ValueError(('invalid exclusion',B,tag,float(bound)))
    worst=max(worst,bound)
    if j:
        for i in reversed(range(start,tag)):
            q=primes[i]
            visit(B+(q,),i+1,extend(Y,q),z*Q(q,q-1),
                  sig*Q(q,q-(1 if q%3==1 else -1)),rep*(1+Q(1,q*q)))
begin=monotonic()
visit((),0,dyadic,Q(1),Q(1),Q(1))
assert todo==0
print(f'Exact rational replay accepted {nodes} complete intervals at h={H}, M={M}, R={R}.')
print('Largest certified odd abundance upper bound',worst,'<',LIMIT)
print('Ceiling at 12 decimal places',upper(10**12*worst),'in units of 10^-12.')
print('Elapsed seconds',round(monotonic()-begin,1))
