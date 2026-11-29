"""Deterministic validation of the deficit formula and its slow convergence."""
import math
import random
from fractions import Fraction

def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, math.isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i, prime in enumerate(sieve) if prime]

def factor(n, primes):
    for p in primes:
        if p*p > n:
            break
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            yield p, e
    if n > 1:
        yield n, 1

def central_val(n,p):
    total = 0
    a, b = 2*n, n
    while a:
        a //= p
        b //= p
        total += a - 2*b
    return total

def exact_deficit(n, h, a, primes):
    val = {}
    for i in range(h):
        for p,e in factor(n-i,primes):
            val[p] = val.get(p,0) + a*e
    return math.prod(p**max(0,e-central_val(n,p)) for p,e in val.items())

def gamma(a, bands):
    val = Fraction(0)
    for j in range(1,bands+1):
        numerator = sum((a-k)*math.comb(j-1,k) for k in range(min(a,j)))
        val += Fraction(numerator,(1 << (j-1))*j*(j+1))
    return float(val)

if __name__ == '__main__':
    primes = primes_to(math.isqrt(2*10**11))
    for n in range(9,151):
        for h in range(1,6):
            for a in (1,2):
                w = math.prod(range(n-h+1,n+1))**a
                assert exact_deficit(n,h,a,primes) == w//math.gcd(w,math.comb(2*n,n))
    print('1420 direct factorial/gcd checks passed')
    print('computed Gamma_1..Gamma_4:',[gamma(a,120) for a in range(1,5)])
    print('closed Gamma_1:',2*(1-math.log(2)))
    rng = random.Random(396)
    for x in (10**5,10**8,10**11):
        measures = ([],[],[])
        for unused in range(2000):
            n = rng.randrange(x,2*x)
            for vector, h, a in zip(measures,(1,8,8),(1,1,2)):
                d = exact_deficit(n,h,a,primes)
                vector.append(math.log(d)/(h*math.log(n)))
        print('x',x,'(A,H)=(1,1),(1,8),(2,8) mean:',*[round(sum(v)/len(v),6) for v in measures])
