"""Rational certificate for the seven-row first-variation bound."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

companion=run_path(str(Path(__file__).with_name("certify.py")))
fl,ce=companion["floor_units"],companion["ceil_units"]
log_interval,mass,third_upper=(companion[k] for k in ("log_interval","mass","triple_upper"))
lglo,lghi=log_interval(F(2))

def sums(a,b,w):
    # Integrals of -log(1-x)/x and log(1+w*x/(1-x))/x.
    # Round each band outwards after exact summation. At b<=1/2 the
    # common positive remainder is <=2 b^(k+1)/(k+1)^2.
    k=35
    dil=sum((b**i-a**i)/i**2 for i in range(1,k+1))
    positive=sum((1-(1-w)**i)*(b**i-a**i)/i**2 for i in range(1,k+1))
    remainder=2*b**(k+1)/(k+1)**2
    h_lo,h_hi=log_interval(b/a)
    v_lo=lglo*h_lo-dil-remainder
    v_hi=lghi*h_hi-dil
    return fl(v_lo),ce(v_hi),ce(positive+remainder)


def precise_integrals():
    v=t=F(0)
    for j in range(2,51):
        w=F(1,2**(j-1));a,b=F(1,j+1),F(1,j)
        _,v_hi,t_hi=sums(a,b,w)
        v+=w*v_hi;t+=t_hi
    # In the tail log(2*(1-alpha))<=log(2), and
    # log(1+w*alpha/(1-alpha))<=w*alpha/(1-alpha)<=w for alpha<=1/2.
    tail=F(1,50*2**49)
    return ce(v+lghi*tail),ce(t+tail)


if __name__=='__main__':
    l_lo,l_hi=mass(F(1),1)
    g=F(125527394897,1099511627776)
    mu_lo,mu_hi=mass(F(1,2),1)
    third=third_upper(600)
    d=l_lo-1+g-third
    v,t=precise_integrals()
    up_lo,up_hi=log_interval(F(25,21)) # upper band from .42 to .5
    _,vc,_=sums(F(21,50),F(1,2),F(1))
    both_marks=up_lo**2/4-2*vc*up_hi
    slack=both_marks/5-up_hi**4/10
    # E F = lambda-4/5+4(g+d)/5-q/5-2d_g/5, d_g<=v.
    variation=fl(l_lo-F(4,5)+F(4,5)*(g+d)-lghi/5-F(2,5)*v
                 +F(3,5)*lglo*(1-lghi)-F(3,5)*mu_hi**2
                 -F(4,5)*(v+t)+slack)
    print("v upper",v,float(v),"T upper",t,float(t))
    print("structural correction lower",fl(slack),float(fl(slack)))
    print("positive variation lower",variation,float(variation))
    for h in range(2,8):
        lower=fl((variation-h*(l_hi-1))/h**2)
        print(h,lower,float(lower))
    assert variation-7*(l_hi-1)>F(1,10000)
