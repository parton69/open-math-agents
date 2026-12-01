# A sharp cofactor minimum at high 3-adic valuation

This package contains a kernel-checked theorem about odd primitive abundant
numbers with a high power of three and a repeated largest prime factor. The
minimum possible cofactor after removing the full power of three is
**162,668,858,035**, provided the power of three has exponent at least 15 and
there are at least 6 distinct prime factors. The minimum has a unique primitive
abundant representative. An explicit example at exponent 14 proves that the
valuation threshold is optimal for this cofactor bound.

The full hypotheses, proof and novelty limitations are in `MATHEMATICS.md`.
The main Lean theorem is `OddCofactor15.sharp_cofactor_minimum`, in
`lean/OddCofactor15/Minimum.lean`.

## Verification

All substantive proof modules were checked with Lean 4.33.1, Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`, `autoImplicit=false`, and
`relaxedAutoImplicit=false`. The 27 certificate modules were checked sequentially
with one thread and a 3 GB memory cap. The serial run including the coordinate
helpers, certificate wrapper, bridge and minimum took 329.55 seconds in the
recorded environment. The equality and
counterexample modules were independently checked as well.

The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
There is no `sorryAx`, additional axiom, or `native_decide`. Exact statement
guards separately spell out the hypotheses and conclusions, including the
expanded `IsLeast` set and the strict cofactor bound for weird PAN.

The local validation used the pinned FormalConjectures environment at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`; this package itself imports only
Mathlib and its own mathematical modules. `verification/VALIDATION.json` lists
source hashes, module results, the relevant pins and resource settings.

## Reproduction

A small Lake project is provided in `lean/`. With Lean and Lake installed,
initialize its pinned Mathlib dependency and cache:

```bash
cd lean
lake update
lake exe cache get
cd ..
python3 verification/check.py --environment lean
```

The checker also accepts an existing Lake project containing the same pinned
Mathlib checkout. It writes compiled files and fresh logs under `verification/`.
It checks modules serially to keep memory bounded. The supplied `lakefile.toml`
is a convenience configuration; the recorded successful validation used the
explicit serial compiler commands described in `verification/check.py`, with
resource settings and per-module results preserved in the validation manifest.

To regenerate the untrusted finite certificates:

```bash
python3 computation/generate_certificate.py
```

The generator performs exact integer arithmetic. Its output is accepted only
through the proved Lean checker and `decide +kernel`; running Python is not a
substitute for the kernel checks. A fresh run of the portable generator
reproduced all 28 certificate files byte for byte; the comparison is recorded
in `verification/REGENERATION.json`.

## Scope and provenance

The new formally verified claim is a precise structural minimum and its
sharpness. It does not settle the existence of odd weird numbers, and no new
numerical discovery or global odd-weird exclusion record is claimed.

The generic prime-coordinate and search-calculus lemmas are adapted from the
existing weird470-refinements archive, which records attribution to the accepted
AndrewRegnier prime-divisor proof and the user's H4 proof (PR 149992). The
cofactor15 certificate and all numerical witnesses in this package were
independently regenerated and checked on 2026-11-30. Additional A16/A15 exploration
JSON files are included as untrusted research data; only the small-cofactor
minimum proved by the Lean modules is claimed as certified here.

`NOVELTY.md` records the focused comparison with primary literature, including
the distinction between this structural theorem and the previously known
computational exclusion of odd weird numbers below specified size bounds.
