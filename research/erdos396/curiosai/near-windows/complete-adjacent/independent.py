"""Independent exact certificate for the two-tag proof, using different tag endpoints."""
from fractions import Fraction as F
from math import comb

unit=1<<256
mesh=8000
v=11
small,large=F(81,1000),F(1,12)

def upper_integer(q): return -((-q).__floor__())

def dickman_tables():
    # Use exact prefix sums for the left/right endpoint quadratures in
    # t*rho(t)=integral_(t-1)^t rho. All errors point outward.
    lo=[unit]*(mesh+1);hi=[unit]*(mesh+1)
    lp=[i*unit for i in range(mesh+2)];hp=lp.copy()
    for i in range(mesh+1,v*mesh+1):
        L=(lp[i]-lp[i-mesh+1])//(i-1)
        U=-((hp[i-mesh]-hp[i])//i)
        lo.append(L);hi.append(U);lp.append(lp[-1]+L);hp.append(hp[-1]+U)
    return lo,hi

def log_interval(a,b):
    # Bounds on the integral of 1/(a+t*(b-a)) by midpoint convexity and trapezoids.
    n=24;d=(b-a)/n
    l=d*sum(1/(a+(F(i)+F(1,2))*d) for i in range(n))
    u=d*((1/a+1/b)/2+sum(1/(a+i*d) for i in range(1,n)))
    return l,u

lo,hi=dickman_tables()
rhov=F(lo[v*mesh],unit)
rho_smooth=F(lo[upper_integer(3*(1-2*small)*mesh)],unit)
tag_lo,tag_hi=log_interval(small,large)
mu=F(2,70*2**70)
own=F(2,70*2**70)
for j in range(3,71):
    a,b=F(1,j+1),F(1,j)
    mass=log_interval(a,b)[1]/2**(j-1);mu+=mass
    if j>=v:
        for k in range(16):
            l=a+(b-a)*k/16;r=a+(b-a)*(k+1)/16
            density_upper=F(hi[(v*(1-r)*mesh).__floor__()],unit)
            own+=density_upper*log_interval(l,r)[1]/2**(j-1)
margin=rho_smooth-mu-F(2,2**11)
weighted_lower=tag_lo**2/2*(rhov*margin-own)
# On success W=choose(K,2); the contribution exceeding 3 is bounded by
# 3 choose(K,4).  Four tags total at most 1/3; their one-site moment factors.
assert all(max(comb(i,2)-3,0)<=3*comb(i,4) for i in range(13))
# For the negative error use an upper bound for rho(v).
lower=(weighted_lower-F(hi[v*mesh],unit)*3*tag_hi**4/24)/3
assert 2*large+F(1,3)==F(1,2) and 4*large<F(1,2)
assert lower>F(1,2**63) and weighted_lower>0
print('fixed tag interval',small,large,'smooth anchor',v)
print('rho(11) lower',float(rhov),'tilted smooth lower',float(rho_smooth),'bad medium upper',float(mu))
print('own deficiency upper',float(own),'weighted success lower',float(weighted_lower))
print('after the fourth-moment truncation, ordinary lower density strictly exceeds',float(lower))
print('rational lower bound rounded down:',(lower*10**34).__floor__(),'/ 10^34')
