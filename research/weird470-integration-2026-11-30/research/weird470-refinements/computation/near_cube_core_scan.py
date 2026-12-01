#!/usr/bin/env python3
"""Exact near-cube obstruction scan for dyadic cores; no primality assumptions."""
import argparse
import json
from pathlib import Path

def cube_root_floor(n):
    r = 1 << ((n.bit_length() + 2) // 3)
    while True:
        nxt = (2 * r + n // (r * r)) // 3
        if nxt >= r:
            break
        r = nxt
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return r

def scan(max_exponent):
    out = {"min_exponent": 2, "max_exponent": max_exponent,
           "lower_interval_count": 0, "full_interval_count": 0,
           "divisor_candidates": [], "supercritical_candidates": []}
    for exponent in range(2, max_exponent + 1):
        M = (1 << exponent) - 1
        t = cube_root_floor(M)
        assert t ** 3 <= M < (t + 1) ** 3
        if t < 2 or t ** 3 + t ** 2 + t > M:
            continue
        out["lower_interval_count"] += 1
        if M ** 2 >= (t * (t + 1)) ** 3:
            continue
        out["full_interval_count"] += 1
        if M % t:
            continue
        d = M // t - t
        p = M + d
        q = t * p + t + 1
        E = t ** 2 * p - (d - t ** 2)
        assert d >= t ** 2 + 1
        assert E == M * (p + 1) - d * q
        assert 0 < d - t ** 2 and d - t ** 2 + (t - 1) * (t + 1) < d
        assert 0 <= E - (t - 1) * q < q
        out["divisor_candidates"].append(exponent)
        if E ** 3 >= M ** 5:
            out["supercritical_candidates"].append({"exponent": exponent,
                "M": str(M), "t": str(t), "d": str(d), "p": str(p),
                "q": str(q), "E": str(E)})
    return out

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("max_exponent", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = scan(args.max_exponent)
    rendered = json.dumps(result, indent=2)
    if args.output:
        args.output.write_text(rendered + "\n")
    print(rendered)
