"""Exact mixed factorial-moment certificate for two fewer missing primes."""
from fractions import Fraction as F
from math import comb, factorial

size = 1 << 240
degree = 34
d = F(27, 20)
zero = (0, 0)
one = (size, size)

def lower(x): return (x*size).__floor__()
def enclosure(x): return (lower(x), -lower(-x))
def add(a,b): return (a[0]+b[0], a[1]+b[1])
def neg(a): return (-a[1], -a[0])
def scaled(a,r):
    if r < 0: return neg(scaled(a,-r))
    r=F(r)
    return ((a[0]*r.numerator)//r.denominator, -((-a[1]*r.numerator)//r.denominator))
def mul(a,b):
    extrema=[a[i]*b[j] for i in (0,1) for j in (0,1)]
    return (min(extrema)//size, -((-max(extrema))//size))
def logratio(j):
    z=F(1,2*j+1)
    s=sum((2*z**(2*k+1)/(2*k+1) for k in range(25)),F(0))
    return (lower(s), -lower(-s-2*z**51/(51*(1-z*z))))

basis=[(0,0),(1,0),(0,1),(0,2)]
indices=[a+b for a in basis for b in basis]
positions={e:k for k,e in enumerate(indices)}
terms=[(a,b,positions[key]) for a,u in enumerate(indices) for b,v in enumerate(indices)
       if (key:=tuple(i+j for i,j in zip(u,v))) in positions]
def weightless(): return [zero]*16
constant=weightless();constant[0]=one
def poly_add(f,g): return [add(a,b) for a,b in zip(f,g)]
def poly_scale(f,r): return [scaled(a,r) for a in f]
def poly_mul(f,g):
    h=weightless()
    for i,j,k in terms: h[k]=add(h[k],mul(f[i],g[j]))
    return h

def input_moments():
    A=[weightless() for _ in range(degree+1)]; C=weightless(); G=weightless()
    for j in range(4,256):
        w=F(1,2**(j-1)); a,b=F(1,j+1),F(1,j); big=j<8
        left,right,diagonal=(4,1,5) if big else (8,2,10)
        p=[logratio(j)]+[enclosure((b**n-a**n)/n) for n in range(1,degree+3)]
        for n in range(degree+1):
            e=add(scaled(p[n],w),scaled(p[n+1],-d))
            e2=add(add(scaled(p[n],w),scaled(p[n+1],-2*d*w)),scaled(p[n+2],d*d))
            A[n][left]=add(A[n][left],e); A[n][right]=add(A[n][right],e)
            A[n][diagonal]=add(A[n][diagonal],e2)
            if n==0:
                G[diagonal]=add(G[diagonal],e2)
                mf=add(scaled(p[0],w),scaled(p[1],-w*d))
                mf2=add(add(scaled(p[0],w),scaled(p[1],-2*w*d)),scaled(p[2],d*d*w))
                C[left]=add(C[left],mf); C[right]=add(C[right],mf)
                C[diagonal]=add(C[diagonal],mf2)
    # The unmarked cofactor contributes log(1-s). In normalized exponential
    # generating functions, the coefficient n is a Bell polynomial in A[j].
    moments=[constant]; O=C
    for n in range(1,degree+1):
        b=weightless()
        for j in range(1,n+1):
            b=poly_add(b,poly_scale(poly_mul(A[j],moments[n-j]),comb(n-1,j-1)))
        moments.append(b);O=poly_add(O,poly_scale(b,F(-1,n)))
    # Each mixed difference has total tag size <= 1/2, and order at most 4.
    # The coefficient l1 norm of the source is bounded by 3*log(64) < 15.
    error=F(1,2**degree*(degree+1))*sum(F(30**r,factorial(r)) for r in range(1,5))
    bound=-lower(-error)
    O=[add(c,(-bound,bound)) for c in O]
    lam=zero
    for j in range(1,71):lam=add(lam,scaled(logratio(j),F(1,2**(j-1))))
    lam=add(lam,(0,-lower(-F(2,70*2**70))))
    return G,O,lam

def assess(H,q,data):
    cov,obs,lam=data; power=constant; G=constant
    for n in range(1,5):
        power=poly_scale(poly_mul(power,cov),F(H,n));G=poly_add(G,power)
    difference=add(enclosure(H-1),scaled(lam,-H))
    S=[mul(difference,c) for c in G]
    S=poly_add(S,poly_scale(poly_mul(G,obs),-H))
    answer=zero
    for i in range(4):
        for j in range(4):answer=add(answer,scaled(S[4*i+j],q[i]*q[j]))
    return F(answer[0],size),F(answer[1],size)

if __name__=='__main__':
    data=input_moments()
    cases={60:[1,F(-43,100),F(-3,5),F(1,2)],64:[1,F(-21,50),F(-29,50),F(47,100)],
           70:[1,F(-2,5),F(-11,20),F(3,7)],90:[1,F(-9,25),F(-49,100),F(1,3)]}
    for h,q in cases.items():
        lo,hi=assess(h,q,data)
        assert lo>0
        density=lo/(36*(h-1)*h**4)
        print(h,'signed second-moment interval',float(lo),float(hi),'lower ordinary density',float(density))
        if h==70:assert density>F(1,10**13)
