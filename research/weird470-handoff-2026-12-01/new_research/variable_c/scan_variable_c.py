#!/usr/bin/env python3
"""Finite exploration of the dyadic two-polynomial family.

All range, congruence, and identity checks use exact integers. For integers
above 2**64, SymPy's isprime result is a probable-prime test, not a proof.
The resulting data are exploratory and are not a Lean certificate.
"""
import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import time

import sympy


def values(m: int, c: int):
    x = 1 << m
    core = x**3 - 1
    d = x*x-(c+1)*x+c**3+c*c-c+1
    p = core+d
    q = (x+c)*(p+1)+1
    excess = core*(p+1)-d*q
    r = x+c-c**3-2
    e = d-(x+c+1)*r-1
    return x, core, d, p, q, excess, r, e


def c_upper(x: int):
    lo, hi = 0, x+1
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3-mid+3 <= x:
            lo = mid
        else:
            hi = mid
    assert lo**3-lo+3 <= x < (lo+1)**3-(lo+1)+3
    return lo


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-m', type=int, default=42)
    parser.add_argument('--out', type=Path, default=Path(__file__).parent)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    small_primes = list(sympy.primerange(2, 200))
    counts, hits = [], []
    for m in range(5, args.max_m+1):
        x = 1 << m
        upper = c_upper(x)
        count_sieved = count_p = count_pair = 0
        first_c = None
        for c in range(3, upper+1, 2):
            xx, core, d, p, q, excess, r, e = values(m,c)
            assert xx == x and 1 <= r < x+c
            assert 2 <= d < core and x**3 < p < q
            assert q <= excess < (r+1)*q
            assert 0 < e and e+r*(x+c+1) < d
            assert excess+e == (r*(x+c+1)+1)*p
            assert core == (x+c)*(d+r)+r+1
            if any((p != ell and p % ell == 0) or
                   (q != ell and q % ell == 0) for ell in small_primes):
                continue
            count_sieved += 1
            if not sympy.isprime(p):
                continue
            count_p += 1
            if not sympy.isprime(q):
                continue
            count_pair += 1
            if first_c is None:
                first_c = c
            hits.append({'m':m, 'c':c, 'p':str(p), 'q':str(q),
                         'excess':str(excess), 'n':str((1 << (3*m-1))*p*q),
                         'primality_status':('deterministic_sympy_below_2^64'
                            if max(p,q) < 2**64 else 'probable_prime_sympy')})
        counts.append({'m':m, 'c_max':upper,
                       'odd_c_tested':max(0,(upper-1)//2),
                       'survive_small_prime_sieve':count_sieved,
                       'first_factor_prime_or_probable':count_p,
                       'pairs_prime_or_probable':count_pair,'first_c':first_c})
    csv_path = args.out/'scan_variable_c_counts.csv'
    with csv_path.open('w') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(counts[0]))
        writer.writeheader(); writer.writerows(counts)
    data = {'scope':{'m_min':5,'m_max':args.max_m,
                     'c_min':3,'c_max_condition':'c^3-c+3 <= 2^m',
                     'only_odd_c':'Even c makes P even and greater than 2'},
            'sympy_version':sympy.__version__,
            'method':'Exact identities; sieve below 200; sympy.isprime',
            'limitations':'Above 2^64 primality is probable, not certified. No infinitude claim.',
            'elapsed_seconds':time.monotonic()-start,
            'total_c_tested':sum(r['odd_c_tested'] for r in counts),
            'total_prime_or_probable_pairs':len(hits),
            'scales_with_hits':sum(r['pairs_prime_or_probable']>0 for r in counts),
            'counts':counts,'hits':hits}
    path=args.out/'scan_variable_c.json'
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k not in ('counts','hits')},indent=2))
    print('first examples',json.dumps(hits[:12],indent=2))


if __name__ == '__main__':
    main()
