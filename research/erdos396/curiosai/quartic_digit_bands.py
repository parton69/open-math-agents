"""Prime-parameter classes for the eight rational roots of the degree-four family."""
from math import gcd,log
from collections import Counter
D=3456
units=[u for u in range(D) if gcd(u,D)==1]
signed=[-13,-11,-7,-5,5,7,11,13]
rows={}
for r in signed:
    a=[0,4*r*(r*r-109),6*r*r-218,4*r,1]
    vals=[0]*5
    for p in units:
        c0=(23-r)*pow(p,-1,288)%288
        for c in range(c0,D,288):
            vals[0]+=1
            for m in range(1,5):
                residue=sum(a[k]*pow(p,k-1-m,D)*pow(c,k,D) for k in range(m+1,5))%D
                # Carry iff the fractional part of Q/p^m is at or above
                # (p+1)/(2p) up to 1/p. For tie at half, c tends to infinity,
                # so the signed main perturbation exceeds the half-digit boundary.
                good=(0<2*residue<D) or (residue==0 and a[m]>0) or (2*residue==D and a[m]<0)
                if not good:break
                vals[m]+=1
    rows[r]=[v/vals[0] for v in vals]
    print(r,rows[r])
cost=[sum(row[j] for row in rows.values()) for j in range(5)]
print('linear weights',cost)
bounds=sorted(set([.02,1.,*(4/(d+1) for d in range(3,201)),*(j/(j+1) for j in range(1,5))]))
total=0
for a,b in zip(bounds,bounds[1:]):
    if a<.02 or b>1:continue
    v=(a+b)/2;d=int(4/v-1);r=int(v/(1-v));free=set(range(r+1,d+1))
    weight=cost[min(4,r)]/2**len(free)
    for indices in [{1,3},{1,2,3}]:
        weight+=2/2**len(indices|free)
    mass=weight*log(b/a)
    total+=mass
    if a>=.45:print(round(a,4),round(b,4),r,d,round(weight,6),round(mass,6))
print('small-prime union bound',total,'lower density',1-total)
