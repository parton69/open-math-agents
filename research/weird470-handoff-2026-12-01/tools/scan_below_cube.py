#!/usr/bin/env python3
"""Reproduce the finite exploration; large hits remain probable primes, not certificates."""
import argparse
import json
from pathlib import Path
import sympy


def scan(first: int, last: int) -> dict:
    count = 0
    hits = []
    for m in range(first, last+1):
        x = 2**m
        limit = int(sympy.integer_nthroot(x, 3)[0])
        while limit**3+limit-1 > x:
            limit -= 1
        for c in range(2, limit+1):
            count += 1
            p = x**3+x*x+c*x+c*c-c**3+1
            q = (x-c)*(p+1)+1
            if sympy.isprime(p) and sympy.isprime(q):
                hits.append({'m':m, 'c':c, 'p':str(p), 'q':str(q),
                             'deterministic_below_2pow64':max(p,q)<2**64})
    return {'range_m':[first,last], 'count_tested':count, 'pairs':hits}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first', type=int, default=4)
    parser.add_argument('--last', type=int, default=40)
    parser.add_argument('--compare', type=Path, help='Compare exact rows with a frozen exploration JSON')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.first < 4 or args.last < args.first:
        parser.error('Require 4 <= first <= last')
    result = scan(args.first, args.last)
    if args.compare:
        expected = json.loads(args.compare.read_text())
        assert all(result[key] == expected[key] for key in result), 'Frozen scan differs'
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'range_m':result['range_m'], 'tested':result['count_tested'],
                      'hits':len(result['pairs']), 'sympy_version':sympy.__version__,
                      'comparison':'passed' if args.compare else 'not requested',
                      'large_hits':'probable primes; no infinitude claim'}, indent=2))
