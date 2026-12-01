# Density one: exact formalization boundary and reproducibility

Date: 2026-11-30. These five Lean sources are frozen after successful strict
Lean 4.33.1 checks. The independent mathematical derivation is in
`density-one-independent-review.md`.

## The mathematical result

For `k ≥ 1`, let `U(k)` assert that **every** pair of distinct odd primes
`p < q` for which `n = 2^k p q` is weird, with abundance
`E = σ(n) − 2n ≥ q`, satisfies

\[
E^3 < (2^{k+1}-1)^5.
\]

The paper argument proves that the exceptional exponents have upper Banach
density zero: for every positive integer `a`, all sufficiently long intervals,
uniformly in their starting point, contain at most their length divided by `a`
exceptions. In particular, the good exponents have natural density one.

This is a statement about exponents with a universal abundance property.
It does not count weird integers or prime pairs, assert a qualifying tuple
exists at any good exponent, assert an exceptional exponent exists, assert
only finitely many exceptions, or solve Erdős problem 470. The restriction
`E ≥ q` is essential to the present result and is retained in every bridge.

The paper argument uses a published Diophantine theorem. Its mathematical
conclusion is unconditional, while the Lean development remains a checked
reduction with one explicit, unproved-in-this-development theorem parameter.

## The external theorem and its precise interface

The external input is Theorem 2.2 of Y. Bugeaud, J.-H. Evertse and K. Győry,
*S-parts of values of univariate polynomials, binary forms and decomposable
forms at integral points*, [arXiv:1708.08290](https://arxiv.org/pdf/1708.08290),
PDF page 3. It bounds the S-part of nonzero integer values of an integer
polynomial with at least two distinct roots by a fixed constant times a
strictly smaller power of its absolute value. Multiple roots are allowed.

The exact proposition left as an explicit Lean parameter is
`DensityOneReduction.CubicValueFiniteness`. For all integers `A,b,c` with

\[
A\ge2,\quad0<b<A,\quad-A^2-b^2<c<2Ab,\quad c+b^2<3Ab,
\]

it asserts that only finitely many nonnegative integers `k` admit an integer
`t ≥ 2` satisfying

\[
A^2b\,2^{k+1}
 = A^2bt^3+A(c+b^2)t^2+(bc+A^3-1)t+A^2b.
\]

The normalized rational cubic has constant coefficient 1 and quadratic
coefficient `(c+b²)/(Ab) < 3`. If it had a single distinct complex root, it
would have to be `(X+1)^3`, contradicting that coefficient. Its values in the
displayed equation are positive and supported on the prime divisors of
`2A²b`. The published theorem therefore bounds `k` and establishes the exact
parameter in ordinary mathematics. This root argument and the application
of the external theorem have not been formalized in these files.

There is **no new axiom declaration**, no `sorry`, and no global assumption
claiming `CubicValueFiniteness`. Final Lean theorems take it as an ordinary
explicit argument. Their standard three-axiom audits do not remove or prove
that argument.

## Checked statements

| Source | Checked conclusion |
| --- | --- |
| `DyadicPairPolynomial.lean` | Two near-cube obstructions at `M` and `A³(M+1)−1` give bounded integers `b,c` and the exact cubic identity above. This is unconditional elementary arithmetic. |
| `DyadicPairPolynomialBridge.lean` | The standalone obstruction is definitionally identical to the existing predicate, and two failures of `U` at `k,k+3r` produce that identity with `A=2^r`. This is unconditional. |
| `ThinShiftDensity.lean` | If, for every `r≥1`, only finitely many `k` have both `bad k` and `bad(k+3r)`, then `∀a≥1, ∃L₀, ∀L≥L₀, a·Nat.count bad L≤L`. Finiteness is an explicit parameter. |
| `DensityOneReduction.lean` | `CubicValueFiniteness` implies finite bad-pair sets by a finite union over bounded coefficient pairs, then `CountDensityOne U`. |
| `UniformDensityOne.lean` | The same explicit parameter implies `∀a≥1, ∃L₀, ∀L≥L₀, ∀x, a·Nat.count (fun j => ¬U(x+j)) L≤L`. |

The natural-number counting formulations avoid division at length zero.
They are mathematically equivalent to the corresponding density-zero
statements. No separate Lean theorem identifying them with a real-valued
`Tendsto` or a library definition of Banach density is claimed.

## Edge cases and quantifier audit

`UnitCubicExponent` quantifies over all natural `p,q` and guards the entire
weird-number conclusion by `1 ≤ k`, prime and odd hypotheses, `p<q`, weirdness,
and `q ≤ E`. Thus `U(0)` holds vacuously. Counts intentionally begin at zero;
this convention cannot create an exception or affect a density statement.

The uniform counting proof fixes `a≥1`, then obtains a common threshold `T`
after all bad pairs with spacings `3,6,...,6a`. Every block of `6a` consecutive
positions beginning beyond `T` contains at most three exceptions. For an
arbitrary starting point `x`, it bounds the first `T` *relative positions* by
`T`, then starts complete blocks at `x+T+6am`, which are all at least `T`.
It does not charge a prefix of size `x`. The resulting length threshold
`L₀=2a(T+3)` is independent of `x`, as required for uniform density one.

The pair parameter is used at each fixed spacing separately. The proof takes
only finitely many such spacings at a time; it does not assume a threshold
uniform over every spacing simultaneously.

## Reproducibility

Pins inherited from the verified original research dependencies:

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Upstream base: `4c5184f2dda579c4da6e794375396a52e3b7029e`.
- Local integration commit: `39df8e6de49be2d539afe00b4cadeede66062c80`.
  The latter is not an upstream-main commit.

All five sources passed with:

```text
-j1 -M2200 -DautoImplicit=false -DrelaxedAutoImplicit=false
```

From `/workspace/scratch/4163180ef221`, the checked builder command was:

```bash
python3 integration470/new_research/build_light.py \
  DyadicPairPolynomial DyadicPairPolynomialBridge ThinShiftDensity \
  DensityOneReduction UniformDensityOne
```

The modules were checked individually in that dependency order. The builder
uses the pinned project environment and prefixes the already verified research
dependency directory to `LEAN_PATH`. Its exact subprocess argument vector,
source hashes, per-module logs, and inherited dependency hashes are recorded
in `density-one-audit.json`. The five source checks all returned exit code 0.
Every audited declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound` in addition to its stated theorem parameters.

## General-base paper corollary

The same paper proof applies to near-cube obstructions among
`M_n=C·g^n−1` for any fixed integers `g≥2` and `C≥1`. A spacing of `3r` uses
`A=g^r`, and the polynomial value becomes `A²b·C·g^n`; its prime support is
contained in the finite set of prime divisors of `g·C·A²b`. The obstruction
exponents again have upper Banach density zero. This extension has been
independently reviewed mathematically; it is not asserted as a newly completed
Lean theorem in the five frozen files.

The published S-part constants are effectively computable. Consequently the
paper proof gives, in principle, an effective density modulus after enumerating
finitely many coefficients for finitely many spacings. No practical numeric
threshold or implemented bound extraction is claimed.
