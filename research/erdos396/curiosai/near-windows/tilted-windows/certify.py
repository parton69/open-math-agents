"""Outward rational constants for the centered prime-mark square."""
from fractions import Fraction as Q

def logarithm(ratio):
    assert 1 <= ratio <= 2
    t=(ratio-1)/(ratio+1)
    lower=2*sum(t**(2*j+1)/(2*j+1) for j in range(18))
    return lower,lower+2*t**37/(37*(1-t*t))

def bounds():
    scale=10**18
    def upper(x):return Q(-((-x*scale).__floor__()),scale)
    def lower(x):return Q((x*scale).__floor__(),scale)
    lam=Q(2,50*2**50)
    for j in range(1,51):
        lam+=upper(logarithm(Q(j+1,j))[1]/2**(j-1))
    vlo=vhi=khi=Q(0)
    for j in range(4,20):
        a,b,w=Q(1,j+1),Q(1,j),Q(1,2**(j-1))
        v=w*(1-w); lo,hi=logarithm(b/a)
        vlo+=lower(v*lo);vhi+=upper(v*hi)
        # Integral of log(1-x) dx/x is minus a positive convergent series.
        correction=sum((b**m-a**m)/m**2 for m in range(1,17))
        khi+=upper(v*((1-w)*hi-correction))
    return lam,vlo,vhi,khi

if __name__=='__main__':
    lam,vlo,vhi,khi=bounds();a=Q(111,40)
    for height in (9,18,64,100,125,132,133):
        gap=2*a*vlo-khi-(lam-1)*(a*a+height*vhi)
        # On the success event T<=S<=H-1, and -T <= (5/8+o(1))*H.
        assert a+Q(5,8)*height<=height
        probability=gap/(height*height)
        print(height,'gap',float(gap),'lower density',float(probability),flush=True)
    assert probability>Q(5,10**9)
    print('lambda <=',lam,'variance in',vlo,vhi,'mixed central moment <=',khi)
