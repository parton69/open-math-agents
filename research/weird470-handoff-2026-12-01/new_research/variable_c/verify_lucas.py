#!/usr/bin/env python3
"""Verify lucas_m24_c157.json using only Python's standard library."""
import json
import math
from pathlib import Path

data=json.loads((Path(__file__).parent/'lucas_m24_c157.json').read_text())
certs=data['certificates']
checked=set()


def verify(n,ancestors=frozenset()):
    assert type(n) is int and n>=2 and n not in ancestors
    if n in checked:
        return
    row=certs[str(n)]
    if row['method']=='trial_division':
        assert n<=1000
        assert all(n%d!=0 for d in range(2,math.isqrt(n)+1))
    else:
        assert row['method']=='full_lucas'
        fs=row['factors']
        assert fs and len({p for p,e in fs})==len(fs)
        assert all(type(p) is int and type(e) is int and 2<=p<n and e>=1 for p,e in fs)
        assert math.prod(p**e for p,e in fs)==n-1
        for p,e in fs:
            verify(p,ancestors|{n})
        a=row['base']
        assert type(a) is int and 1<a<n
        assert pow(a,n-1,n)==1
        assert all(pow(a,(n-1)//p,n)!=1 for p,e in fs)
    checked.add(n)


for n in data['roots']:
    verify(n)
assert len(checked)==len(certs), 'Unreachable certificate nodes'
print(json.dumps({'roots':data['roots'],'nodes_verified':len(checked),
                  'result':'exact full-Lucas certificate verified',
                  'verification_dependencies':'Python standard library only'},indent=2))
