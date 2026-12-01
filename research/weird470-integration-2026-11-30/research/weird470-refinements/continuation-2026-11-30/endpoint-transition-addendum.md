# An exact weakening of the endpoint prime-gap hypothesis

Research and formalization by **parton69 with ChatGPT**, 30 November 2026.

This addendum strengthens the endpoint construction in `new-results.md`.
It does not replace or alter that earlier note or its frozen source audit.

## The conditional theorem

Let (p<q) range over consecutive primes, and put (g=q-p). Suppose there
is an integer (P_0) such that every such pair with (p\ge P_0) satisfies

\[
\boxed{6g(g-2)\le p.}
\]

Then the accepted Melfi-type prime-pair criterion on Left to Solve yields
infinitely many primitive weird numbers. The prime-gap assumption remains
open; this result proves its implication for primitive weird numbers.

For odd consecutive primes, the hypothesis is equivalently

\[
g\le 1+\sqrt{p/6+1}.
\]

It is weaker than (6g^2\le p), proved sufficient in the preceding endpoint
result. The leading square-root coefficient remains (1/\sqrt6); the new
argument gains an asymptotic additive unit in the allowed gap. It does not
increase the leading coefficient beyond (1/\sqrt6).

The exact Lean statement uses natural-number subtraction:

```lean
∃ M : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → M ≤ p → p < q →
  (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
  6 * (q-p) * (q-p-2) ≤ p
```

All prime pairs used in the construction start above 2, so their gaps are
positive even integers and the truncated subtraction has the intended value.

## The new unconditional arithmetic ingredient

`TransitionDyadicScales.lean` proves the following statement without any
assumption about primes:

\[
\boxed{\forall B\in\mathbb N\ \exists j,K\in\mathbb N:\quad
j\ge B,\quad K\text{ even},\quad
6K^2+6K+2\le4^j\le6K(K+2).}
\]

Set (K_j=\lfloor\sqrt{4^j/6}\rfloor). The elementary square-root bounds give

\[
K_{j+1}\in\{2K_j,2K_j+1\}.
\]

The earlier `OddDyadicScales.lean` proves that odd (K_j) occur arbitrarily
late. Its proof observes that eventual evenness forces exact doubling; the
positive integer defect (4^j-6K_j^2) would then grow by a factor of 4 at each
step, contradicting the rounding bound, which grows only by a factor of 2.

The new proof treats the other parity as well. If the (K_j) were eventually
odd, then (K_{j+1}+1=2(K_j+1)). The positive integer defect

\[
6(K_j+1)^2-4^j
\]

would again grow by a factor of 4, whereas its square-root rounding bound
grows only by a factor of 2. Hence even (K_j) also occur arbitrarily late.
There must therefore be arbitrarily late transitions from an even (K_j)
to an odd (K_{j+1}): absence of later transitions would force every term
after a sufficiently late even term to remain even.

At such a transition, write (K=K_j) and (X=4^j). Then

\[
K_{j+1}=2K+1,\qquad 6(2K+1)^2\le4X,
\]

so integrality gives (6K^2+6K+2\le X). Taking (j\ge2), we have

\[
X\equiv0\pmod8,\qquad6(K+1)^2\equiv6\pmod8,
\]

because (K) is even. The strict upper square-root bound

\[
X<6(K+1)^2
\]

therefore improves to (X\le6(K+1)^2-6=6K(K+2)). These are precisely the
two margins needed for the stronger gap hypothesis.

## Conversion to prime pairs

Choose one of these scales large enough that the following two even cuts
lie above a fixed prime exceeding the gap threshold:

\[
X,\qquad Y=X-2K-2.
\]

For any even cut (x\le X) in this range, let (P<x<Q) be the enclosing
consecutive primes. Since (P,Q>2), their gap (g) is even. If (g\ge K+2),
then the assumed gap bound and the upper arithmetic margin give

\[
P\ge6g(g-2)\ge6(K+2)K\ge X,
\]

contradicting (P<x\le X). Consequently (g\le K). Since (P<x), the next
prime satisfies (1\le Q-x\le K-1).

At the two cuts this supplies primes

\[
q=X+b,\qquad p=X-2K-2+t,\qquad1\le b,t\le K-1.
\]

Put (a=2K+2-t), so that (p=X-a). Then

\[
b+3<a,\qquad a\le2K+1,\qquad a+b\le3K,
\]

and hence

\[
a(a+b)\le(2K+1)3K=6K^2+3K<X.
\]

With (k=2j-2), we have (X=2^{k+2}). These are the hypotheses of the
stronger Melfi-type criterion already formalized in the accepted parent
reduction and its divisor proof. The unbounded choices of (j) provide
unbounded (k), which is the parent reduction's required prime-pair input.

## Relation to prior work and the catalogue

Melfi's original paper proves a more restrictive prime-pair criterion and
derives conditional infinitude under the eventual bound

\[
q-p<0.1\sqrt p.
\]

The accepted Left to Solve route by **@KoaOkano** already gives the
coefficient (2/5). The earlier result in this research package reaches

\[
q-p\le\sqrt{p/6}.
\]

The present addendum further weakens the exact sufficient hypothesis while
keeping that leading coefficient. The platform implementation is intended
as a strengthening of the same new `R1.H2.R3` route, with the arithmetic
child proved unconditionally and the analytic prime-gap child still open.
It is not a solution of either main part of Erdős problem 470.

Primary sources and proof provenance:

- Giuseppe Melfi, *On the conditional infiniteness of primitive weird
  numbers*, Journal of Number Theory 147 (2015), 508–514,
  [DOI](https://doi.org/10.1016/j.jnt.2014.07.024),
  [author repository PDF](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content).
- The accepted [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos470.erdos_470.parts.ii.R1.lean)
  and [divisor proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.parts.ii.R1.H1.lean),
  credited to **@biondadave**.
- The accepted [coefficient (2/5) route](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos470.erdos_470.parts.ii.R1.H2.R1.lean),
  credited to **@KoaOkano**.
- `OddDyadicScales.lean` and `new-results.md` in this research package provide
  the preceding endpoint proof and the earlier source audit.

Targeted searches for the exact shifted gap expression and square-root
constant did not locate an earlier matching statement. The original paper
and the accepted 470 files at the audited upstream snapshot were inspected.
This documents the novelty search; it does not certify absolute priority.

## Kernel validation

`TransitionDyadicScales.lean` was checked with Lean 4.33.1 against the same
pinned Mathlib and Formal Conjectures environment as the frozen earlier
results, with `autoImplicit=false` and `relaxedAutoImplicit=false`.
The compiler exited successfully. The final theorem depends only on the
standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The companion `endpoint-transition-audit.json` records its exact source and
log hashes, dependency source hash, options, pins, and scope. Validation of
the combined platform reduction and its official checker is recorded
separately by the publication workflow.
