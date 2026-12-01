#!/usr/bin/env python3
"""Verify the two frozen Lucas certificates using exact Python integers only."""
import argparse
import json
import math
from pathlib import Path


def verify_file(path: Path) -> dict:
    payload = json.loads(path.read_text())
    nodes = payload['certificates']
    completed = set()
    active = set()

    def visit(n: int) -> None:
        if n in completed:
            return
        assert n >= 2 and n not in active, (n, 'invalid or circular node')
        active.add(n)
        node = nodes[str(n)]
        if node['method'] == 'trial_division':
            assert n <= 1000
            assert all(n % d for d in range(2, math.isqrt(n) + 1))
        else:
            assert node['method'] == 'full_lucas'
            factors = node['factors']
            assert factors and len({p for p, _ in factors}) == len(factors)
            assert all(2 <= p < n and e >= 1 for p, e in factors)
            assert math.prod(p ** e for p, e in factors) == n - 1
            for p, _ in factors:
                visit(p)
            a = node['base']
            assert 1 < a < n and pow(a, n - 1, n) == 1
            assert all(pow(a, (n - 1) // p, n) != 1 for p, _ in factors)
        active.remove(n)
        completed.add(n)

    for root in payload['roots']:
        visit(root)
    assert completed == {int(key) for key in nodes}, 'Unreachable certificate nodes'
    return {'file': str(path), 'roots': payload['roots'],
            'verified_nodes': len(completed), 'exact_integer_checks': 'passed'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificates', type=Path, nargs='*')
    args = parser.parse_args()
    package = Path(__file__).resolve().parents[1]
    paths = args.certificates or [
        package/'new_research/variable_c/lucas_m24_c157.json',
        package/'new_research/below_cube/lucas_m15_c8.json']
    print(json.dumps([verify_file(path) for path in paths], indent=2))
