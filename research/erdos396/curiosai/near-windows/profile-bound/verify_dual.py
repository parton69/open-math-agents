"""Check both nine-window dual certificates from exact integers with Python's standard library."""
from fractions import Fraction as F
from functools import cache
from math import comb,prod
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parent
LOW=[F(1,9),F(1,4),F(1,4),F(1,3),F(1,3),F(1,2),F(2,3),F(3,4)]
BUDGET=[3,4,4,6,6,8,9,12]

def all_states():
    def generate(prefix,residual):
        if len(prefix)==8:
            yield tuple(prefix);return
        lower=LOW[len(prefix)];k=0
        while k*lower<residual:
            yield from generate(prefix+[k],residual-k*lower);k+=1
    return sorted(generate([],F(1)),key=lambda r:(sum(r),r))

def verify(grid,target):
    states=all_states();n=len(states);assert n==128
    raw=json.loads((ROOT/f'moments-{grid}.json').read_text());S=raw['scale'];mom=raw['moments'];assert [tuple(r['r']) for r in mom]==states
    assert all(0<=r['lo']<=r['hi'] for r in mom)
    bits=[(a[5]+2*a[6]+3*a[7],a[1]+a[2],a[3]+a[4]) for a in states];groups=sorted(set(bits));G=[tuple(int(z==g) for z in bits) for g in groups];ones=(1,)*n
    C=[a[0]+a[1]+a[3]+sum(a[5:]) for a in states]
    def binom(x,r):return prod(comb(a,b) if a>=b else 0 for a,b in zip(x,r))
    @cache
    def term(r):
        assert len(r)==8 and all(type(i) is int and i>=0 for i in r);return tuple(binom(x,r) for x in states)
    def weight(r):return sum(a*b for a,b in zip(BUDGET,r))
    def functions(tag):
        kind,*args=tag
        if kind=='site':return tuple(int(s==tuple(args[0])) for s in states),ones
        if kind=='unmarked':return G[args[0]],G[args[1]]
        r=tuple(args[0]);a=term(r)
        if kind=='one-sided':assert 2*weight(r)<=12;return a,G[args[1]]
        t=tuple(args[1]);b=term(t)
        if kind=='simplex':assert weight(r)+weight(t)<=12;return a,b
        assert kind=='two-sided' and 2*weight(r)+weight(t)<=12
        return a,tuple(u*v for u,v in zip(b,G[args[2]]))
    inv=[[(i,(-1)**(sum(r)-sum(s))*binom(r,s)) for i,s in enumerate(states) if all(v<=w for v,w in zip(s,r))] for r in states]
    @cache
    def estimate(a):
        co=[sum(a[i]*w for i,w in row) for row in inv]
        lo=sum(v*m['lo' if v>=0 else 'hi'] for v,m in zip(co,mom));hi=sum(v*m['hi' if v>=0 else 'lo'] for v,m in zip(co,mom))
        return max(lo,0),min(hi,S*max(a))
    cert=json.loads((ROOT/f'dual-{target}-1.json').read_text());D=cert['denominator'];terms=[];price=0
    for tag,y in cert['coefficients']:
        a,b=functions(tag);al,au=estimate(a);bl,bu=estimate(b);assert al<=au and bl<=bu
        terms.append((y,a,b));price+=y*(al*bl if y>0 else au*bu)
    err=0
    for i,ci in enumerate(C):
        for j in range(i,len(C)):
            cj=C[j];cost=abs(ci-cj) if target=='variation' else 2*int(ci+cj<=1)
            val=sum(y*(a[i]*b[j]+b[i]*a[j]) for y,a,b in terms);err=max(err,val-D*cost)
    assert err==({'variation':2,'near':9}[target])
    bound=F(price,D*S*S)-F(err,2*D)
    print(grid,target,'states',n,'unordered pairs',n*(n+1)//2,'price terms',len(terms),'pointwise excess',err,'certified mean',bound,flush=True)
    return bound

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--grid',type=int,default=252000);grid=p.parse_args().grid
    from runpy import run_path
    f=next(x for x in [ROOT.parent/'medium-sieve/certify.py',ROOT.parent.parent/'medium-sieve/certify.py'] if x.is_file());mass=run_path(str(f))['mass']
    tau=mass(F(1,9),1)[1];lam=mass(F(1),1)[1];v=verify(grid,'variation');a=verify(grid,'near');nine=(v-tau-9*(lam-1))/81;pair=a-2*tau
    assert nine>0 and pair>F(7,100)
    if grid==252000:assert nine>F(5535,10**8) and pair>F(7720,10**5)
    print('nine-factor lower density',nine,float(nine),'two-factor lower density',pair,float(pair))
