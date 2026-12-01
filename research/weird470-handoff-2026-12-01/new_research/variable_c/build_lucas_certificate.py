#!/usr/bin/env python3
"""Generate and independently verify a full Lucas primality DAG.

SymPy is used only to discover factorizations; certificate acceptance uses
exact standard-library integer arithmetic, recursive Lucas tests, and trial
division for leaves <= 1000. Generated Lean remains unverified until compiled.
"""
import json
import math
from pathlib import Path
import sympy

ROOTS = [4722366764341975018609, 79228908648168414443901911531]
OUT = Path(__file__).parent
certificates = {}


def build(n):
    if str(n) in certificates:
        return
    if n <= 1000:
        assert n >= 2 and all(n%d for d in range(2,math.isqrt(n)+1))
        certificates[str(n)] = {'method':'trial_division'}
        return
    fs = {int(p):int(e) for p,e in sorted(sympy.factorint(n-1).items())}
    for p in fs:
        build(p)
    a = 2
    while not (pow(a,n-1,n)==1 and all(pow(a,(n-1)//p,n)!=1 for p in fs)):
        a += 1
    certificates[str(n)] = {'method':'full_lucas','base':a,
                            'factors':[[p,e] for p,e in fs.items()]}


def verify(n, active=None):
    active = set() if active is None else active
    assert n not in active, 'Circular dependency'
    active.add(n)
    cert=certificates[str(n)]
    assert n>=2
    if cert['method']=='trial_division':
        assert n<=1000
        assert all(n%d for d in range(2,math.isqrt(n)+1))
    else:
        fs=cert['factors']
        assert fs and len({p for p,e in fs})==len(fs)
        assert all(p>=2 and e>=1 and p<n for p,e in fs)
        assert math.prod(p**e for p,e in fs)==n-1
        for p,e in fs:
            verify(p,active)
        a=cert['base']
        assert 1<a<n and pow(a,n-1,n)==1
        assert all(pow(a,(n-1)//p,n)!=1 for p,e in fs)
    active.remove(n)


def prime_proof(p):
    return '(by norm_num)' if p<=1000 else 'prime_'+str(p)


def lean_theorem(n,cert):
    if n<=1000:
        return ''
    fs=cert['factors']; a=cert['base']
    fact=' * '.join(str(p)+((' ^ '+str(e)) if e>1 else '') for p,e in fs)
    out=[f'theorem prime_{n} : Nat.Prime {n} := by',
         f'  apply lucas_primality {n} {a}',
         '  · reduce_mod_char',
         '  · intro ell hell hdvd',
         f'    rw [show {n} - 1 = {fact} by norm_num] at hdvd']
    if len(fs)>1:
        out+=['    simp only [hell.dvd_mul, or_assoc] at hdvd',
              '    rcases hdvd with '+' | '.join('h' for _ in fs)]
    for p,e in fs:
        indent='    ' if len(fs)==1 else '    · '
        proof=(f'Nat.prime_eq_prime_of_dvd_pow hell {prime_proof(p)} '+('hdvd' if len(fs)==1 else 'h')
               if e>1 else f'(Nat.prime_dvd_prime_iff_eq hell {prime_proof(p)}).mp '+('hdvd' if len(fs)==1 else 'h'))
        out.append(indent+f'have heq : ell = {p} := {proof}')
        pad='    ' if len(fs)==1 else '      '
        out += [pad+'subst ell',pad+'reduce_mod_char',pad+'decide']
    return '\n'.join(out)+'\n'


for n in ROOTS:
    build(n)
for n in ROOTS:
    verify(n)
payload={'roots':ROOTS, 'method':'Recursive full Lucas; deterministic trial-division leaves <=1000',
         'verified_with':'Python exact integers only; no probabilistic primality in verification',
         'certificates':certificates}
(OUT/'lucas_m24_c157.json').write_text(json.dumps(payload,indent=2)+'\n')
parts=['/-\nExplicit Lucas certificates for the variable dyadic example m=24,c=157.\nNo discovery or size-record claim. Generated Lean awaits kernel verification.\n-/\nimport DyadicGeneral\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Tactic.ReduceModChar\n\nnamespace WeirdAbundance.VariableCPrimes\n\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 10000\n']
for n,cert in certificates.items():
    result=lean_theorem(int(n),cert)
    if result:
        parts.append(result)
p,q=ROOTS
parts.append(f'''theorem primitive_weird_at_twenty_four :
    (2 ^ 71 * {p} * {q}).Weird ∧
      ∀ a ∈ (2 ^ 71 * {p} * {q}).properDivisors, ¬ a.Weird := by
  exact DyadicGeneral.primitive_weird_of_primes 24 {p} {q} 157
    (by norm_num) (by norm_num) (by norm_num) prime_{p} prime_{q}
    (by norm_num [DyadicGeneral.first, DyadicFamily.core, DyadicGeneral.offset])
    (by norm_num [DyadicGeneral.second, DyadicGeneral.first,
      DyadicFamily.core, DyadicGeneral.offset])

theorem excess_at_twenty_four :
    DyadicGeneral.excess 16777216 157 = 1022645456294093390771256056134800616 := by
  norm_num [DyadicGeneral.excess, DyadicGeneral.second, DyadicGeneral.first,
    DyadicFamily.core, DyadicGeneral.offset]

end WeirdAbundance.VariableCPrimes
''')
(OUT/'VariableCPrimes.lean').write_text('\n'.join(parts))
print(json.dumps({'root_count':len(ROOTS),'certificate_nodes':len(certificates),
                  'lucas_nodes':sum(c['method']=='full_lucas' for c in certificates.values()),
                  'all_exact_checks_passed':True,'lean_status':'not yet compiled'},indent=2))
