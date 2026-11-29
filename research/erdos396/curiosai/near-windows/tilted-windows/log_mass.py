"""Exact one-dimensional integrals for the 249-shift log-mass perturbation."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from functools import lru_cache

here = Path(__file__).resolve().parent
logarithm = run_path(str(here / "certify.py"))["logarithm"]
scale = 10**21
d = Q(4,3)

def down(x):return Q((x*scale).__floor__(),scale)
def up(x):return -down(-x)

def enclose():
    lam=Q(2,50*2**50)
    for j in range(1,51):
        lam+=up(logarithm(Q(j+1,j))[1]/2**(j-1))
    vhi=blo=khi=mu_hi=Q(0)
    for j in range(4,256):
        a,b=Q(1,j+1),Q(1,j);w=Q(1,2**(j-1))
        assert w<d*a
        low,high=logarithm(b/a)
        @lru_cache(None)
        def mass(r):return (b**r-a**r)/r
        def negative_moment(s):
            # Integral of x^s log(1-x) dx/x. Its omitted absolute tail is
            # at most the integral of x^(s+15)/(15(1-b)).
            partial=sum((mass(i+s)/i for i in range(1,15)),Q(0))
            return -partial-mass(15+s)/(15*(1-b)),-partial
        i0,j0=negative_moment(0);i1,j1=negative_moment(1);i2,j2=negative_moment(2)
        vhi+=up(w*high-2*d*w*mass(1)+d*d*mass(2))
        blo+=down(w*low-d*w*mass(1)+w*i0-d*j1)
        khi+=up(w*high-2*d*w*mass(1)+d*d*w*mass(2)+w*j0-2*d*w*i1+d*d*j2)
        log1_low,_=logarithm((1-a)/(1-b))
        mu_hi+=up(d*(b-a)+(w-d)*log1_low)
    assert mu_hi<0
    return lam,vhi,blo,khi,mu_hi

if __name__ == "__main__":
    lam,v,b,k,m=enclose();a=Q(179,40)
    for h in [18,64,133,200,240,248,249]:
        gap=2*a*b-k+m*m-(lam-1)*(a*a+h*v)
        lower=gap/(4*h*h)
        assert a+d*h<=2*h
        print(h,'gap',float(gap),'density lower',float(lower),flush=True)
    print('lambda upper',lam,'v upper',v,'b lower',b,'diagonal k upper',k,'negative coefficient upper',m)
    assert lower>0
