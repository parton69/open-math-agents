"""Construct or replay an exact pointwise dual witness for adjacent marked profiles.

SciPy proposes coefficients. The replay uses integer arithmetic throughout.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb,prod
from pathlib import Path
import argparse
import json
import numpy as np

HERE=Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['build','verify']);p.add_argument('--grid',type=int,default=252000);p.add_argument('--peeled',action='store_true');p.add_argument('--target',choices=['variation','near','full'],default='variation');p.add_argument('--export',action='store_true');p.add_argument('--pilot',type=int,default=0);p.add_argument('--rescale',type=int,default=1);p.add_argument('--price-cap',type=float,default=8);p.add_argument('--family',default='base');p.add_argument('--adapt',action='store_true');args=p.parse_args()
    from profile_families import configuration
    specs,_=configuration(args.family);suffix='' if args.family=='base' else '-'+args.family
    doc=json.loads((HERE/f'moments-{args.grid}{suffix}.json').read_text());scale=doc['scale'];entries=doc['moments'];states=[e['r'] for e in entries];n=len(states);S=np.asarray(states,dtype=np.int64)
    # Matrix for product binomial inversion, including all feasible count vectors.
    inv=np.zeros((n,n),dtype=np.int64)
    for j,r in enumerate(states):
        for i,v in enumerate(states):
            if all(a<=b for a,b in zip(v,r)):
                inv[i,j]=(-1)**(sum(r)-sum(v))*prod(comb(b,a) for a,b in zip(v,r))
    mlo=np.array([e['lo'] for e in entries],dtype=np.int64);mhi=np.array([e['hi'] for e in entries],dtype=np.int64)
    mid=inv.astype(float)@((mlo.astype(float)+mhi)/(2*scale));mid=np.maximum(mid,0);mid/=mid.sum()
    x,y=np.triu_indices(n);ones=np.ones(n,dtype=np.int64)
    U=np.stack([sum(S[:,i] for i,z in enumerate(specs) if z[3]==j) for j in range(1+max(z[3] for z in specs if z[3] is not None))],axis=1)
    # Historical base dual labels use (giant bin number, lower middle count, upper middle count).
    if args.family=='base':U=np.stack([S[:,5]+2*S[:,6]+3*S[:,7],U[:,0],U[:,1]],axis=1)
    _,ui=np.unique(U,axis=0,return_inverse=True)
    categories=[(ui==j).astype(np.int64) for j in range(max(ui)+1)]
    fs=[];names=[]
    def add(a,b,tag):fs.append((a,b));names.append(tag)
    for i,s in enumerate(states):add((np.arange(n)==i).astype(np.int64),ones,['site',s])
    for i,j in combinations_with_replacement(range(len(categories)),2):add(categories[i],categories[j],['unmarked',i,j])
    weights=[int(120*z[1]) for z in specs];assert all(F(w,120)==z[1] for w,z in zip(weights,specs));terms=[]
    for r in states:
        wt=sum(a*b for a,b in zip(r,weights))
        if 0<wt<120:
            a=np.array([prod(comb(v,w) if v>=w else 0 for v,w in zip(s,r)) for s in states],dtype=np.int64)
            terms.append((wt,r,a))
    for i,(wa,ra,a) in enumerate(terms):
        for wb,rb,b in terms[i:]:
            if wa+wb<=120:add(a,b,['simplex',ra,rb])
        if wa<=60:
            for j,u in enumerate(categories):add(a,u,['one-sided',ra,j])
        if args.peeled:
            for wb,rb,b in terms:
                if 2*wa+wb<=120 or (args.adapt and 2*wa<120):
                    for j,u in enumerate(categories):
                        active=np.flatnonzero(b*u)
                        if not len(active):continue
                        if 2*wa+wb>120:
                            # On the visible opposite profile, other factors consume their minimum sizes.
                            residual=max(1-sum((int(S[k,i])-int(rb[i]))*specs[i][0] for i in range(len(rb))) for k in active)
                            if 2*F(wa,120)+residual>1:continue
                        add(a,b*u,['two-sided',ra,rb,j])
    C=sum(S[:,i] for i,z in enumerate(specs) if z[2])
    if args.target=='variation':cost2=abs(C[x]-C[y])
    elif args.target=='near':cost2=2*(C[x]+C[y]<=1).astype(np.int64)
    else:cost2=2*((C[x]==0)&(C[y]==0)).astype(np.int64)
    cert=HERE/(f'dual-{args.target}-{int(args.peeled)}{suffix}'+('-adapt' if args.adapt else '')+'.json');D=10**8
    if args.mode=='build':
        from scipy import sparse
        from scipy.optimize import linprog
        use=np.argsort(-mid)[:args.pilot] if args.pilot else np.arange(n)
        known=np.isin(np.arange(n),use);subset=known[x]&known[y];xx,yy=x[subset],y[subset]
        fit=mid*known;fit/=fit.sum();compact=[];indices=[];unique=set()
        for k,(a,b) in enumerate(fs):
            row=sparse.csr_matrix(a[xx]*b[yy]+a[yy]*b[xx]);key=(row.indices.tobytes(),row.data.tobytes())
            if row.nnz and key not in unique:unique.add(key);compact.append(row/2);indices.append(k)
        A=sparse.vstack(compact);rhs=[(fit@fs[i][0])*(fit@fs[i][1]) for i in indices]
        sol=linprog(cost2[subset]/2,A_eq=A,b_eq=np.asarray(rhs)*args.rescale,bounds=(0,None),method='highs-ds');print('proposal',sol.success,None if sol.fun is None else sol.fun/args.rescale,A.shape,flush=True)
        if sol.success:prices=sol.eqlin.marginals
        else:
            # Degenerate tiny masses can cause an inaccurate infeasibility report.
            # The independent product law satisfies all equalities. Optimize the
            # pointwise dual directly with bounded prices, starting from zero.
            witness=fit[xx]*fit[yy]*(1+(xx!=yy));assert max(abs(A@witness-np.array(rhs)))<1e-11
            dual=linprog(-np.array(rhs),A_ub=A.T,b_ub=cost2[subset]/2,bounds=(-args.price_cap,args.price_cap),method='highs-ds')
            if not dual.success:raise ValueError(dual.message)
            print('bounded dual',-dual.fun,flush=True);prices=dual.x
        coef=[0]*len(fs)
        for i,val in zip(indices,prices):coef[i]=int(round(D*val))
        if args.pilot:
            slip=cost2*D
            for c,(a,b) in zip(coef,fs):
                if c:slip-=c*(a[x]*b[y]+a[y]*b[x])
            fees=np.zeros(n,dtype=np.int64);np.minimum.at(fees,x,slip);np.minimum.at(fees,y,slip)
            for i in np.flatnonzero(~known):coef[i]+=int(fees[i])
        cert.write_text(json.dumps({'denominator':D,'coefficients':[(tag,v) for tag,v in zip(names,coef) if v]},separators=(',',':'))+'\n')
    data=json.loads(cert.read_text());D=data['denominator'];weights={json.dumps(k):v for k,v in data['coefficients']};coef=[weights.get(json.dumps(k),0) for k in names];assert sum(v!=0 for v in coef)==len(weights)
    if args.export:
        idx={};vec=[];terms=[]
        def label(w):
            key=tuple(map(int,w))
            if key not in idx:idx[key]=len(vec);vec.append(key)
            return idx[key]
        for c,(a,b) in zip(coef,fs):
            if c:terms.append((label(a),label(b),c))
        target=HERE/(cert.stem+'-vectors.json');target.write_text(json.dumps({'states':states,'counts':C.tolist(),'features':vec,'terms':terms,'denominator':D},separators=(',',':'))+'\n')
    # Certified means with Newton coefficients preserve cancellation between states.
    cache={}
    def expectation(v):
        key=tuple(map(int,v))
        if key not in cache:
            t=tuple(map(int,v@inv));lo=sum(c*int(mlo[i] if c>=0 else mhi[i]) for i,c in enumerate(t));hi=sum(c*int(mhi[i] if c>=0 else mlo[i]) for i,c in enumerate(t));cache[key]=(max(0,lo),min(scale*max(key),hi))
            assert cache[key][0]<=cache[key][1]
        return cache[key]
    price=0;slack=cost2*D
    overflow=sum(abs(c)*2*int(a.max())*int(b.max()) for c,(a,b) in zip(coef,fs));assert overflow+int(cost2.max())*D<2**63
    for c,(a,b) in zip(coef,fs):
        if not c:continue
        al,au=expectation(a);bl,bu=expectation(b)
        price+=c*(al*bl if c>0 else au*bu)
        slack-=c*(a[x]*b[y]+a[y]*b[x]);
    lower=F(price,D*scale**2)+F(int(slack.min()),2*D)
    # Group the correlated linear errors before taking absolute values.  All
    # numbers below are arbitrary-precision integers in units of (2*scale)^2.
    centre=[int(l)+int(h) for l,h in zip(mlo,mhi)];width=[int(h)-int(l) for l,h in zip(mlo,mhi)];gradient=[0]*n;constant=0;quadratic_error=0
    linear={}
    def newton(a):
        key=tuple(map(int,a))
        if key not in linear:
            co=tuple(map(int,a@inv));nz=[(i,k) for i,k in enumerate(co) if k];linear[key]=(nz,sum(k*centre[i] for i,k in nz),sum(abs(k)*width[i] for i,k in nz))
        return linear[key]
    for c,(a,b) in zip(coef,fs):
        if not c:continue
        an,ac,ar=newton(a);bn,bc,br=newton(b);constant+=c*ac*bc;quadratic_error+=abs(c)*ar*br
        for i,k in an:gradient[i]+=c*bc*k
        for i,k in bn:gradient[i]+=c*ac*k
    linear_error=sum(w*abs(g) for w,g in zip(width,gradient));newlower=F(constant-linear_error-quadratic_error,D*(2*scale)**2)+F(int(slack.min()),2*D)
    print('center',float(F(constant,D*(2*scale)**2)),'grouped lower',float(newlower),'raw lower',float(lower),flush=True)
    lower=max(lower,newlower)
    print('complete states',n,'unordered pairs',len(x),'dual terms',len(weights),'min pointwise slack',F(int(slack.min()),2*D),'certified lower',lower,float(lower),flush=True)
    return lower

if __name__=='__main__':main()
