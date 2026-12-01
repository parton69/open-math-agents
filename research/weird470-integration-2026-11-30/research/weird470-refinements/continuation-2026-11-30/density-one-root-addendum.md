# Algebraic root condition: formalization addendum

This addendum extends the frozen five-module density-one checkpoint. It does
not alter those sources, their proof logs, or their audit. The original paper
proof and its external Diophantine input retain their stated mathematical
scope, including the condition `E ≥ q` on weird tuples.

## Newly checked algebra

`CubicDistinctRoots.normalized_cubic_two_distinct_roots` proves that, for any
rationals `α,β` with `α<3`, the polynomial

\[
X^3+\alpha X^2+\beta X+1
\]

has two distinct roots over **every algebraically closed field of
characteristic zero**. In particular its scope includes the complex numbers.

The proof uses the existing factorization of a split monic polynomial into
its roots. If all roots were equal to `z`, the degree-three polynomial would
equal `(X−z)^3`. Its quadratic coefficient gives `z=−α/3`, so this root lies
in the rational subfield. Its constant coefficient then gives `z³=−1`.
Injectivity of an odd power on the rationals yields `z=−1`, hence `α=3`, a
contradiction. The argument does not assume squarefreeness, a nonzero
discriminant, or a particular value of `β`.

`IntegerCubicRoots.integer_cubic_two_distinct_roots` transfers this result to
the integer polynomial

\[
Q_{A,b,c}(X)=A^2bX^3+A(c+b^2)X^2+(bc+A^3-1)X+A^2b.
\]

Its hypotheses are exactly `A≥2`, `b>0` and `c+b²<3Ab`. These are weaker than
the full coefficient guards supplied by the paired-obstruction reduction.
The normalized coefficients are rational:

\[
\alpha=\frac{c+b^2}{Ab},\qquad
\beta=\frac{bc+A^3-1}{A^2b}.
\]

The proof verifies the scalar identity after mapping the integer polynomial
into any algebraically closed characteristic-zero field. A separate theorem
`integer_cubic_ne_zero` proves `Q≠0` from `A≥2` and `b>0` by inspecting its
leading coefficient. All three audited algebraic declarations use only
`propext`, `Classical.choice` and `Quot.sound`.

## General Diophantine interface

The checked bridge replaces the family-specific finiteness input
with the following standard general statement:

> For every nonzero integer polynomial `f` with at least two distinct complex
> roots, and fixed integers `m>0` and `g≥2`, only finitely many nonnegative
> integers `k` admit an integer `t` with `f(t)=m g^k`.

This is the proposition `PolynomialPowerValueFiniteness`. It is an explicit
theorem parameter, not a global axiom or a newly proved Diophantine theorem.
It follows from Bugeaud–Evertse–Győry, Theorem 2.2, by using the finite
nonempty prime set consisting of prime divisors of `mg`. Every displayed
value is positive and its S-part is itself. The published estimate therefore
bounds `k`. The integer argument `t` may be negative; the theorem also allows
multiple roots provided at least two distinct roots remain.

Specialize `f=Q`, `m=2A²b` and `g=2`. The identity

\[
(2A^2b)2^k=A^2b\,2^{k+1}
\]

then supplies the exact `CubicValueFiniteness` parameter of the frozen density
development. Its set of exponents with witnesses `t≥2` is a subset of the
general set allowing any integer `t`. An independent mathematical review
found this interface and specialization sound. The Lean theorem
`cubic_finiteness_of_polynomial_power_finiteness` now verifies this entire
specialization, including the complex-root instance.

The final theorem
`unit_uniform_density_one_of_polynomial_power_finiteness` derives the exact
uniform counting conclusion of the frozen development from this single
general finiteness parameter. Every family-specific algebraic step and every
counting step in this reduction is now kernel-checked.

## Verification status at this checkpoint

| Source | Status |
| --- | --- |
| `CubicDistinctRoots.lean` | Passed strict Lean 4.33.1 with `-M2200`; 19.390 seconds. |
| `IntegerCubicRoots.lean` | Passed strict Lean 4.33.1 with `-M3000`; 1.880 seconds. Two harmless warnings identify one redundant trailing `ring` tactic. |
| `CubicPowerFinitenessBridge.lean` | Passed strict Lean 4.33.1 with the separately authorized `-M4200` import cap; 5.453 seconds, peak RSS 3,230,376 KB. Both audited final declarations use only the standard three axioms. |

All three new modules passed with `-j1 -DautoImplicit=false
-DrelaxedAutoImplicit=false`, alongside the memory caps recorded above.
There are five audited new declarations in total, all using only `propext`,
`Classical.choice` and `Quot.sound` in addition to their explicit theorem
parameters. The lower-cap import failures were resource failures; the final
source was unchanged between its capped attempt and its successful check.

The root argument that was a paper-only step in the earlier checkpoint, and
the transfer from the general finiteness statement, are now formalized. The
general Diophantine finiteness theorem remains external. No unconditional
Lean theorem asserting density one is claimed. The final reduction has the
explicit parameter `PolynomialPowerValueFiniteness`; it is a standard
general consequence of the published theorem, not a bespoke hypothesis
about weird numbers or the bounded cubic family.

The first five modules, their proof logs, their builder/report, and their
notes and audit remain byte-for-byte unchanged. Their earlier frontier is
superseded only by the additional checked steps stated in this addendum.

Primary external source: Y. Bugeaud, J.-H. Evertse and K. Győry,
*S-parts of values of univariate polynomials, binary forms and decomposable
forms at integral points*, [arXiv:1708.08290](https://arxiv.org/pdf/1708.08290),
Theorem 2.2, PDF page 3.
