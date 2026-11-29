"""Outward integer integration of the factorial moments of eight marked PD(1) counts."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import argparse
import json
import numpy as np

HERE=Path(__file__).resolve().parent
SCALE=10**14
WEIGHT=128
# Coordinates in order: deficient low, deficient/paid middles, and three giant bins.
BANDS=[[(F(1,j+1),F(1,j),WEIGHT//2**(j-1)) for j in range(4,9)],
       [(F(1,4),F(1,3),32)], [(F(1,4),F(1,3),96)],
       [(F(1,3),F(1,2),64)], [(F(1,3),F(1,2),64)],
       [(F(1,2),F(2,3),128)], [(F(2,3),F(3,4),128)], [(F(3,4),F(1),128)]]
LOW=[min(a for a,b,w in band) for band in BANDS]

def states(low=LOW):
    feasible=[]
    def visit(v,s):
        if len(v)==len(low):
            feasible.append(tuple(v));return
        h=low[len(v)];i=0
        while s+i*h<1:
            visit(v+[i],s+i*h);i+=1
    visit([],F(0));return sorted(feasible,key=lambda r:(sum(r),r))

def integration(N,upper,bands=BANDS):
    bins=[]
    for cat in bands:
        intervals=[]
        for a,b,w in cat:
            assert (N*a).denominator==(N*b).denominator==1
            shift=0 if upper else 1
            intervals.append((int(N*a)+shift,int(N*b)+shift-1,w))
        bins.append(intervals)
    div=WEIGHT*np.arange(1,N+1,dtype=np.int64)
    by=defaultdict(list)
    for r in states([min(a for a,b,w in band) for band in bands]):by[sum(r)].append(r)
    zero=by[0][0];mom={zero:SCALE};prev={zero:np.full(N+1,SCALE,dtype=np.int64)}
    for level in range(1,max(by)+1):
        curr={}
        for r in by[level]:
            num=np.zeros(N+1,dtype=np.int64)
            for i,v in enumerate(r):
                if not v:continue
                par=list(r);par[i]-=1;pr=prev[tuple(par)]
                # Prefix arrays are monotone. Even summing all positive contributions
                # before any subtractions, the numerator below is < 2^63.
                assert int(pr[-1]) < 4*SCALE
                for a,b,w in bins[i]:
                    num[a:] += w*pr[:N+1-a]
                    num[b+1:] -= w*pr[:N-b]
            assert 8*8*WEIGHT*4*SCALE+int(div[-1]) < 2**63
            if upper:num[1:]+=div-1
            num[1:]//=div
            np.cumsum(num,out=num);curr[r]=num;mom[r]=int(num[-1])
        prev=curr
    return mom

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('grid',type=int,nargs='?',default=252000);p.add_argument('--family',default='base');args=p.parse_args();n=args.grid
    from profile_families import configuration
    specs,bands=configuration(args.family)
    assert n>0 and n%2520==0
    lo=integration(n,False,bands);hi=integration(n,True,bands)
    rows=[{'r':r,'lo':lo[r],'hi':hi[r]} for r in lo]
    assert all(0<=v['lo']<=v['hi'] for v in rows)
    suffix='' if args.family=='base' else '-'+args.family
    (HERE/f'moments-{n}{suffix}.json').write_text(json.dumps({'grid':n,'scale':SCALE,'moments':rows},separators=(',',':'))+'\n')
    print(n,len(rows),max((v['hi']-v['lo'])/SCALE for v in rows),flush=True)
