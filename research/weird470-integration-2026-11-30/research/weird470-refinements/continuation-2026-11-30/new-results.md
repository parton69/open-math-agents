# Two further refinements for Erdős problem 470

**Maurizio Parton (`@parton69`), with ChatGPT, 30 November 2026.**

This addendum gives an endpoint improvement to a conditional infinitude
criterion and a sharp asymptotic remainder estimate for the high-excess
divisor-block model. Neither open part of Erdős problem 470 is solved.

## 1. The endpoint prime-gap criterion

Assume that there is an integer `P₀` such that every pair of consecutive
primes `P<Q` with `P≥P₀` satisfies

\[
6(Q-P)^2\le P.
\]

Then there are infinitely many primitive weird numbers. Thus the coefficient
\(1/\sqrt6\) is included in the square-root prime-gap criterion; it is not
necessary to assume a fixed coefficient strictly below it. The displayed
prime-gap assumption remains unproved.

The arithmetic ingredient is the accepted Melfi criterion: for
\(X=2^{k+2}\), primes \(X-a,X+b\) produce a primitive weird
\(2^k(X-a)(X+b)\) if \(b+3<a\) and \(a(a+b)<X\).

### The parity margin

There are arbitrarily large integers \(j\) for which an odd integer \(K\)
satisfies

\[
6K^2\le4^j<6(K+1)^2.
\]

To prove this, set \(K_j=\lfloor\sqrt{4^j/6}\rfloor\). The square-root
bounds give \(2K_j\le K_{j+1}\le2K_j+1\). If every sufficiently late
\(K_j\) were even, exact doubling would hold forever. But
\(D_j=4^j-6K_j^2\) is a positive integer, because \(3\nmid4^j\).
Exact doubling makes \(D_j\) grow by a factor of four each step, while
\(D_j<12K_j+6\) permits only linear growth in \(K_j\), a contradiction.
`OddDyadicScales.lean` proves this using natural-number square roots, with no
real-analysis or irrationality premise.

Fix a sufficiently large such scale and put \(X=4^j\). At either even cut
\(x=X\) or \(x=X-2K\), let \(P\le x<Q\) be the enclosing consecutive
primes. They are beyond the assumed threshold, and

\[
6(Q-P)^2\le P\le x\le X<6(K+1)^2.
\]

The even gap is at most \(K\), hence at most \(K-1\) since \(K\) is odd.
The odd prime \(P\) lies strictly below the even cut, so
\(Q-x\le K-2\). The two cuts therefore supply primes
\(q=X+b\) and \(p=X-2K+t\) with \(1\le b,t\le K-2\).
Set \(a=2K-t\). Then

\[
K+2\le a\le2K-1,\qquad b\le K-2,\qquad b+3<a,
\]
\[
a(a+b)\le(2K-1)(3K-3)=6K^2-9K+3<X.
\]

Melfi's criterion applies with \(k=2j-2\). The unbounded exponents yield
unbounded primitive weird numbers. The complete prime-pair construction is
provided in the separate candidate reduction
`Erdos470.erdos_470.parts.ii.R1.H2.R3`; its platform validation is recorded
by the catalogue-integration workflow.

### Relation to existing work

Melfi's published convenient coefficient was \(1/10\). The current accepted
Left to Solve reduction by `@KoaOkano` already proves the coefficient \(2/5\),
so that coefficient is not claimed as new here. Our earlier research package
proved every positive coefficient \(c\) with \(6c^2<1\). The present proof
adds the endpoint using parity and an unbounded subsequence of scales. It does
not assert that this endpoint is the optimal possible prime-gap criterion.

## 2. A sharp remainder beyond the unit cubic coefficient

Use the unrestricted integer divisor-block model:

\[
3\le M,\quad2\le d<M,\quad p=M+d<q,\quad
E=M(p+1)-dq>0,
\]

and assume there is no representation
\(E=a+bp+cq\) with integer \(0\le a,b,c\le M\). Retain the
**high-excess hypothesis \(E\ge q\)**. Then

\[
\boxed{(E^3-M^5)^3<M^{14}.}
\]

Equivalently, for positive real roots,

\[
E^3<M^5+M^{14/3}.
\]

There is also a fully integral coefficient bound: for every integer
\(r\ge1\) with \(r^3\le M\),

\[
\boxed{(r+2)E^3<(r+3)M^5.}
\]

Thus the upper coefficient of \(E^3/M^5\) tends to one as the core grows,
with an explicit error term. No optimality claim is made for the shift `+2`
in the latter convenient estimate.

### Proof

When \(E^3<M^5\), the conclusions follow immediately. Otherwise the earlier
orbit proof produces an integer \(t\ge2\) satisfying

\[
M\ge t(t^2+t+1),\qquad M^2<[t(t+1)]^3,\qquad E<t(t+1)M.
\]

The last inequality was already established inside the previous proof; this
addendum retains it in the witness theorem's conclusion. The identity

\[
(t+3)(t^2+t+1)^2-t(t+2)(t+1)^3=4t^2+5t+3>0
\]

then gives \((t+2)E^3<(t+3)M^5\). If \(D=E^3-M^5\ge0\), this says
\((t+2)D<M^5\). The near-cube upper bound implies
\(M<(t+2)^3\); cubing and cancelling the positive factor \(M\) yields
\(D^3<M^{14}\). Moreover \(r^3\le M\) forces \(r\le t\), so
\((r+2)D\le(t+2)D<M^5\), proving the integral estimate.

`AsymptoticCubic.lean` proves both model statements and their bridges to
actual `Nat.Weird` numbers
\(n=2^kpq\), \(k\ge1\), with distinct odd primes \(p<q\),
\(M=2^{k+1}-1\), and integer \(E=\sigma(n)-2n\). These bridges retain
\(E\ge q\). They do not assert a uniform subquadratic excess bound in the
complementary regime \(E<q\).

This restriction cannot simply be dropped. The existing certificate
`WeirdAbundance.Construction.near_one_third_example` in the original
`Construction.lean` proves that
\(2^{15}\cdot65537\cdot1433916791\) is primitive weird. Here
\(M=65535\) and \(E=1427199248<q\). Exact integer arithmetic gives
\(E^3>2400M^5\), and consequently
\((E^3-M^5)^3>M^{14}\). This is an obstruction to extending the new
remainder unchanged to the complementary regime, using an already known
and already certified example; it is not a claim of a new weird number.

## 3. Sharpness of the remainder

The coefficient one and exponent fourteen in the polynomial remainder are
sharp in the **unrestricted arithmetic model**. Use the already certified
block-free family, valid for every integer \(t\ge2\):

\[
M=t^3+t^2+t,\quad d=t^2+1,\quad p=M+d,\quad q=tp+t+1,
\]
\[
E=t^2p-1=t^5+2t^4+t^3+t^2-1.
\]

For the range \(t\ge14\) used below, all the model hypotheses, including
the excess identity and \(q\le E\), are verified. Write \(D=E^3-M^5\).
Explicit positive-polynomial
certificates give, for \(t\ge14\),

\[
D\ge t^{14}-189t^{12},\quad
D^3>t^{42}-567t^{40},\quad
M^{14}\le t^{42}+32766t^{41}.
\]

Consequently, for any integers \(a<b\) with \(b>0\), and for arbitrarily
large \(t\),

\[
aM^{14}<bD^3.
\]

For instance \(t=33333b+14+\max(B,0)\) works and is at least any prescribed
integer \(B\). `AsymptoticSharpness.lean` proves these quantitative statements
and proves that any uniform rational coefficient in
\(b(E^3-M^5)^3\le aM^{14}\) must satisfy \(b\le a\).

This is an asymptotic obstruction, not a finite exceptional maximum. The
same estimates show the remainder grows like \(M^{14/3}\) along the family,
so a smaller uniform order cannot suffice. The formal certificate is stated
as the rational inequalities above, without fractional powers or limits.

**The family does not impose primality or a dyadic core.** Sharpness among
actual weird numbers, or even among dyadic block-free cores, is not asserted.

## 4. Verification and provenance

The three new modules passed Lean 4.33.1 with `autoImplicit=false` and
`relaxedAutoImplicit=false`. All ten printed declaration audits use only
`propext`, `Classical.choice`, and `Quot.sound`: one scale theorem, six cubic
theorems, and three sharpness theorems.
There are no proof admissions, new axioms or native-decision shortcuts in
the new sources. The ten unchanged source dependencies of the cubic module
were recompiled successfully as well.

The dependency pins are unchanged from the earlier research package:

- Lean: `leanprover/lean4:v4.33.1`.
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.

Exact source hashes, successful compile logs, options and declaration counts
are recorded in `new-results-audit.json`. The mathematical arguments and
their scope received a separate internal hand review in addition to the
kernel checks. Independent mathematical and prior-art review remains welcome.

## Sources and novelty limitations

1. G. Melfi, *On the conditional infiniteness of primitive weird numbers*,
   Journal of Number Theory 147 (2015), 508–514,
   [doi:10.1016/j.jnt.2014.07.024](https://doi.org/10.1016/j.jnt.2014.07.024).
   [University-hosted full text](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content).
2. The accepted [Melfi arithmetic proof by @biondadave](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.parts.ii.R1.H1.lean).
3. The accepted [prime-interval reduction by @KoaOkano](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos470.erdos_470.parts.ii.R1.H2.R1.lean), inspected from upstream base
   `4c5184f2dda579c4da6e794375396a52e3b7029e`; the local integration checkout
   used for the audit was `39df8e6de49be2d539afe00b4cadeede66062c80`.
4. The [earlier research continuation](https://github.com/lefttosolve2/open-math-agents/issues/149404#issuecomment-7291185745)
   and its [complete source archive](https://github.com/user-attachments/files/35641872/weird470-research-2026-11-30.zip),
   SHA256 `e3f29ced0303fa4467ce42335ec408504113292953972f93aa38f4769b97c173`.

Focused primary-source searches on 30 November 2026 did not locate an earlier
statement of the endpoint \(1/\sqrt6\) or these asymptotic cubic remainder
bounds. This is a limited prior-art check, not an exhaustive priority claim.
The classical divisor-block methods and the accepted platform proofs on which
the new arguments depend remain explicitly credited.
