# Unit cubic abundance bounds at a density of exponents

Research and formalization by **parton69 with ChatGPT**, 30 November 2026.

## Statement and scope

For an exponent (k\ge1), let (U(k)) mean the following uniform assertion:
whenever

\[
n=2^kpq
\]

is weird, (p<q) are distinct odd primes, and its excess

\[
E=\sigma(n)-2n
\]

satisfies **(E\ge q)**, then

\[
\boxed{E^3<(2^{k+1}-1)^5.}
\]

The new results are

\[
\boxed{U(k)\ \text{or}\ U(k+3),}
\]

and the stronger counting consequence that at least four exponents in each
aligned block

\[
6m,6m+1,\ldots,6m+5
\]

satisfy (U). Thus the set of exponents having this uniform unit cubic
bound has **lower natural density at least (2/3)**.

This is a density of exponents. It does not count weird numbers or prime
tuples, assert that a weird tuple exists at each of these exponents, or
assert that any exponent fails (U). The conjecture that every dyadic
exponent satisfies (U) remains open in this research. The hypothesis

\[
E\ge q
\]

continues to be essential: the already certified examples in the
complementary regime do not obey a uniform cubic bound of this size.
No optimality claim is made for the lower density (2/3).

The Lean predicate `UnitCubicExponent` includes the assumption (k\ge1)
inside the universal implication, so (U(0)) is true vacuously. This
convention makes the finite counts convenient and has no effect on the
natural density.

## The arithmetic separation theorem

The existing `PrimeCoreAbundance.lean` establishes the following necessary
condition for an admissible high-excess arithmetic tuple to satisfy

\[
E^3\ge M^5.
\]

There must be an integer (t) with

\[
2\le t<M,\qquad t\mid M,\qquad
t^3+t^2+t\le M,\qquad M^2<[t(t+1)]^3. \tag{1}
\]

The new theorem proves that condition (1) **cannot hold simultaneously at

\[
M\quad\text{and}\quad8M+7. \tag{2}
\]

To see this, suppose (t) satisfies (1). Its lower bound immediately gives

\[
(2t)^3<8M+7.
\]

For the upper bound put

\[
A=8t^3+12t^2+6t-6.
\]

For (t\ge2), the exact positive-polynomial identity

\[
\begin{aligned}
A^2-64[t(t+1)]^3
&=4(3t-1)(4t^3-9t-9)\\
&=48(t-2)^4+368(t-2)^3+948(t-2)^2\\
&\qquad+840(t-2)+100>0
\end{aligned}
\]

shows that (8M<A). It follows that

\[
8M+7<(2t+1)^3.
\]

Consequently the integer cube-root floor of (8M+7) is (2t), an even
integer. Any witness (u) satisfying (1) at a nonnegative core (N) must
equal its integer cube-root floor: its lower bound gives (u^3\le N),
while its upper bound gives (N<(u+1)^3). A witness at (N=8M+7) would
therefore have (u=2t). This contradicts (u\mid8M+7), since the latter
number is odd.

The separation theorem is purely integer arithmetic. It does not assume
that (M) is dyadic, nor does it assume any prime-factor hypotheses.

## Dyadic exponents and the finite count

For the cores associated with weird numbers,

\[
M_k=2^{k+1}-1,
\qquad M_{k+3}=8M_k+7.
\]

If (M_k) lacks the obstruction (1), the existing arithmetic theorem gives

\[
U(k).
\]

If it has the obstruction, the new separation theorem rules it out at

\[
M_{k+3},
\]

and therefore gives (U(k+3)). This proves the disjunction without assuming
that an actual supercritical weird tuple exists at either exponent.

The original research package already proves (U(k)) whenever

\[
3\mid k+1,
\]

because then the core is one less than an integer cube. In a block of six
exponents, the offsets 2 and 5 are therefore good. The separation theorem
supplies at least one good offset from each of the disjoint pairs

\[
\{0,3\},\qquad\{1,4\}.
\]

This proves the four-of-six result. If (G(L)) counts the (k<L) satisfying

\[
U(k),
\]

the Lean module also proves the exact finite inequalities

\[
\boxed{G(6m)\ge4m,\qquad 2L\le3G(L)+10.}
\]

The second follows by taking complete blocks of six and bounding the
remaining block length by five. Dividing by (3L) gives the claimed lower
natural density; the exceptional exponent zero is immaterial.

## Formalization, provenance, and novelty check

`NearCubeSuccessor.lean` contains the arithmetic theorem, the actual
`Nat.Weird` bridge, the six-exponent count, and the finite density estimate.
It imports the unchanged `PrimeCoreAbundance.lean` from the original
research archive and uses that module's near-cube divisor theorem and
cube-minus-one theorem. Those earlier results are not claimed as new in
this addendum.

The classical setup for numbers of the form (2^kpq), including the core
notation and excess identity, appears in Douglas E. Iannucci,
[*On primitive weird numbers of the form (2^kpq)*](https://arxiv.org/abs/1504.02761),
2015. The immediate proof input is the near-cube obstruction in our
[archived research package](https://github.com/user-attachments/files/35641872/weird470-research-2026-11-30.zip),
also described in its `notes/prime-core-abundance.md`.

A focused primary-source search did not locate an earlier matching
separation or exponent-density statement. This documents the search, not
an absolute-priority certification. The theorem is an abundance result;
it does not settle either part of Erdős problem 470 and does not justify
an artificial solved node in that problem's reduction tree.

The complete source passed strict Lean 4.33.1 kernel checking against the
pinned Formal Conjectures and Mathlib environment, with no warnings.
The four printed axiom audits list only `propext`, `Classical.choice`, and
`Quot.sound`. Exact source, dependency, log, and note hashes are recorded
in `near-cube-successor-audit.json`. The mathematical argument and its
scope were independently reviewed by a second research agent.
