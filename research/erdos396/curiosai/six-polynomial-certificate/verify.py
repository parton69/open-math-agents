"""Exact verifier for an admissible Schinzel tuple for the six-term window.

Coefficients in all arrays are in ascending degree order. Only the Python
standard library is used. The output gives a common modulus and strict
threshold on z, so the resulting criterion is effective.
"""
import json
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from pathlib import Path

def trim(f):
    f=list(f)
    while f and not f[-1]:
        f.pop()
    return f

def plus(f,g):
    res=[0]*max(len(f),len(g))
    for h in (f,g):
        for i,a in enumerate(h):
            res[i]+=a
    return trim(res)

def scale(f,k):
    return trim([k*a for a in f])

def mul(f,g):
    if not f or not g:
        return []
    res=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            res[i+j]+=a*b
    return trim(res)

def power(f,n):
    res=[1]
    for _ in range(n):
        res=mul(res,f)
    return res

def compose(f,g):
    res=[]
    for a in reversed(f):
        res=plus(mul(res,g),[a])
    return res

def ev(f,n):
    res=0
    for a in reversed(f):
        res=res*n+a
    return res

def exact_scalar_div(f,d):
    assert all(a%d==0 for a in f)
    return [a//d for a in f]

def divQ(f,g):
    rem=list(map(Fraction,f))
    quotient=[Fraction(0)]*max(0,len(f)-len(g)+1)
    while len(rem)>=len(g):
        i=len(rem)-len(g)
        a=rem[-1]/g[-1]
        quotient[i]=a
        rem=plus(rem,[0]*i+scale(g,-a))
    d=lcm(*(a.denominator for a in quotient+rem))
    u=[int(d*a) for a in quotient]
    r=[int(d*a) for a in rem]
    assert scale(f,d)==plus(mul(u,g),r)
    return d,u,r

def primes(n):
    return [q for q in range(2,n+1) if all(q%p for p in range(2,isqrt(q)+1))]

def factors(n):
    n=abs(n);r={}
    p=2
    while p*p<=n:
        while n%p==0:
            r[p]=r.get(p,0)+1;n//=p
        p+=1
    if n>1:r[n]=1
    return r

def valuation(x,p):
    assert x
    e=0
    while x%p==0:
        x//=p;e+=1
    return e

def modpoly(f,p):
    return trim([a%p for a in f])

def remp(f,g,p):
    r=modpoly(f,p);g=modpoly(g,p)
    inv=pow(g[-1],-1,p)
    while len(r)>=len(g):
        a=r[-1]*inv%p
        r=modpoly(plus(r,[0]*(len(r)-len(g))+scale(g,-a)),p)
    return r

def powp(f,n,g,p):
    r=[1]
    while n:
        if n%2:r=remp(mul(r,f),g,p)
        f=remp(mul(f,f),g,p);n//=2
    return r

def gcdp(f,g,p):
    while g:f,g=g,remp(f,g,p)
    return modpoly(scale(f,pow(f[-1],-1,p)),p)

def irreducible(f,p):
    d=len(f)-1
    assert p in primes(p) and f[-1]%p
    assert powp([0,1],p**d,f,p)==[0,1]
    for ell in factors(d):
        g=modpoly(plus(powp([0,1],p**(d//ell),f,p),[0,-1]),p)
        assert gcdp(modpoly(f,p),g,p)==[1]

def root_bound(f):
    f=trim(f)
    if not f:return 0
    return 1+sum(abs(a) for a in f[:-1])//abs(f[-1])

def main():
    path=Path(__file__).with_name("factors.json")
    data=json.loads(path.read_text())
    progression=json.loads(path.with_name("progression.json").read_text())
    z0=progression["seed"]
    h=[76768739,422793660,582120000]
    w=plus([0,1],scale(h,-2))
    k=plus(scale(w,19404000),[7046561])
    x=exact_scalar_div(plus(power(k,2),[-1050**2-21121]),-2100)
    E=exact_scalar_div(plus(power(x,2),[-11881]),9240)
    assert len(E)==9 and E[-1]>0
    N0=ev(E,z0)
    S=set(primes(48)) | set(progression["auxiliary_primes"])
    for row in data:S.update(factors(row["coefficients"][-1]))
    constants=[]
    for j in range(6):
        a=[1]
        for row in data:
            if row["shift"]==j:a=mul(a,row["coefficients"])
        c=E[-1]//a[-1]
        assert scale(a,c)==plus(E,[-j])
        S.update(factors(c));constants.append(c)
    assert len(data)==13
    rows=[]
    for row in data:
        f=row["coefficients"];q=row["fixed_divisor"];m=row["carry_index"]
        assert f[-1]>0 and gcd(*f)==1
        irreducible(f,row["irreducibility_prime"])
        d,u,r=divQ(scale(E,q**m),power(f,m))
        S.update(factors(d))
        rows.append((f,q,m,d,u,r))
    S=sorted(S)
    assert S==sorted(set(primes(48))|{71,79,83,97,127,137})
    assert sum(len(f)-1 for f,*_ in rows)==48
    M=1;Z=0
    print("shift, degree, fixed part, carry position, residue, denominator, remainder sign")
    for row,(f,q,m,d,u,r) in zip(data,rows):
        scale0=prod(p**valuation(ev(f,z0),p) for p in S)
        assert q==scale0
        M=lcm(M,q,d)
        for p in S:M=lcm(M,p**(valuation(ev(f,z0),p)+1))
        residue=ev(u,z0)%d
        sign=(r[-1]>0)-(r[-1]<0) if r else 0
        assert (2*residue>d) or (2*residue==d and sign>0) or (residue==0 and sign<0)
        for v in (r,plus(power(f,m),scale(r,2)),plus(power(f,m),scale(r,-2)),
                  plus(f,[-q*max(S)])):
            if v:Z=max(Z,root_bound(v))
        assert all(v[-1]>0 for v in [plus(power(f,m),scale(r,-2)),plus(power(f,m),scale(r,2)),plus(f,[-q*max(S)])])
        print(row["shift"], len(f)-1,q,m,residue,d,sign)
    # Distinct polynomial primes at sufficiently large parameters.
    for k,(f,q,*_) in enumerate(rows):
        for g,kq,*_ in rows[:k]:
            diff=plus(scale(g,q),scale(f,-kq));assert diff
            Z=max(Z,root_bound(diff))
    # Make E large and preserve enough of its actual base-p carries on the
    # selected residue class for every possible fixed prime.
    Z=max(Z,root_bound(plus(E,[-6])))
    for p in S:
        demand=sum(valuation(N0-j,p) for j in range(6))
        h=0;pp=1;count=0
        while count<demand and pp<=2*N0:
            h+=1;pp*=p
            if 2*(N0%pp)>=pp:count+=1
        assert count>=demand
        M=lcm(M,pp)
    assert set(factors(M))==set(S)
    print("fixed shift constants",constants)
    print("fixed primes",S)
    print("modulus factored",factors(M))
    print("modulus",M)
    print("strict threshold on z",Z)
    print("PASS, 13 distinct primitive irreducible polynomial forms")
    print("base point",z0)
    print("On this progression above the threshold, simultaneous primality of all 13 normalized values implies the full six-term divisibility.")

if __name__=="__main__":main()
