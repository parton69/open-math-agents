"""Independent rational quadrature for the 133-term bound."""
from fractions import Fraction as Q

def integral(j, n=32768, scale=10**22):
    # Integrate 1/(j+t) on [0,1]. Convexity gives midpoint lower and trapezoid upper.
    midpoint = sum((2*scale)//(2*j*n+2*i+1) for i in range(n))
    trapezoid = sum(-((-scale)//(j*n+i)) for i in range(1,n))
    endpoints = Q(1,2*j*n)+Q(1,2*(j+1)*n)
    return Q(midpoint,scale),Q(trapezoid,scale)+endpoints

def check():
    log_bounds={j:integral(j) for j in range(1,51)}
    lm=sum(hi/2**(j-1) for j,(lo,hi) in log_bounds.items())+Q(2,50*2**50)
    v_lo=v_hi=k_hi=Q(0)
    for j in range(4,20):
        a,b=Q(1,j+1),Q(1,j); w=Q(1,2**(j-1)); c=w*(1-w)
        lo,hi=log_bounds[j];v_lo+=c*lo;v_hi+=c*hi
        # Integrate the upper polynomial log(1-x)<=-x-...-x^9/9.
        k_hi+=c*((1-w)*hi-sum((b**s-a**s)/s**2 for s in range(1,10)))
    h=133;a=Q(111,40)
    low=(2*a*v_lo-k_hi-(lm-1)*(a*a+h*v_hi))/h**2
    assert low>Q(55,10**10)
    print('independent density lower',float(low),'H',h,flush=True)

if __name__=='__main__':check()
