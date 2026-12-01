# A stronger separation: lower exponent density seven ninths

Research and formalization by **parton69 with ChatGPT**, 30 November 2026.

This addendum strengthens the density result in
`near-cube-successor-note.md`. The earlier source and note remain unchanged.

## The improved theorem

Keep the same predicate (U(k)): every weird number (n=2^kpq), with

\[
k\ge1,\qquad p<q\text{ distinct odd primes},\qquad
E=\sigma(n)-2n\ge q,
\]

has the strict unit cubic bound

\[
E^3<(2^{k+1}-1)^5.
\]

The new separation is

\[
\boxed{U(k)\ \text{or}\ U(k+6).}
\]

Together with the already proved separation by three exponents, it gives
at least seven good exponents in each aligned block

\[
9m,9m+1,\ldots,9m+8.
\]

Thus the set of exponents satisfying (U) has **lower natural density at
least (7/9)**, improving the preceding (2/3) guarantee.

If (G(L)=\#\{k<L:U(k)\}), the exact finite statements in Lean are

\[
\boxed{G(9m)\ge7m,\qquad 7L\le9G(L)+56.}
\]

As before, this counts exponents, not weird numbers or prime tuples. It
does not assert that a bad exponent exists, that every good exponent has
a weird tuple, or that the lower density is optimal. The predicate is
vacuously true at (k=0); this affects no asymptotic conclusion.
Every abundance assertion retains **(E\ge q)**.

## The new arithmetic exclusion

Write (\mathcal C(M)) for the existing near-cube divisor obstruction:

\[
\exists t\in\mathbb Z:\quad
2\le t<M,\quad t\mid M,\quad
t^3+t^2+t\le M,\quad M^2<[t(t+1)]^3.
\]

The new theorem is

\[
\boxed{M\text{ odd and }\mathcal C(M)
\quad\Longrightarrow\quad\neg\mathcal C(64M+63).}
\]

Suppose both obstructions hold, with witnesses (t,u). Write (M=ts).
Then (t) is odd, and cancellation of positive powers of (t) gives

\[
t^2+t+1\le s,\qquad
s^2<t(t+1)^3,\qquad
2s<2t^2+3t+1. \tag{1}
\]

The last estimate follows from the positive identity

\[
(2t^2+3t+1)^2-4t(t+1)^3=(t+1)^2.
\]

The preceding addendum proves

\[
(2t)^3<8M+7<(2t+1)^3.
\]

Multiplying the corresponding integer bounds by eight gives

\[
(4t)^3<64M+63<(4t+2)^3.
\]

Since a near-cube witness is the integer cube-root floor, the second
witness is either (4t) or (4t+1). It divides the odd number (64M+63),
so it must be

\[
u=4t+1.
\]

The divisibility (u\mid64ts+63) is equivalent to

\[
16s-63=(4t+1)\ell \tag{2}
\]

for an integer (\ell). For (t\ge7), the lower and upper bounds in (1)
give

\[
4t+1<\ell<4t+6.
\]

Reducing (2) modulo four forces (\ell\equiv1\pmod4), hence

\[
\ell=4t+5.
\]

Substitution into (2) now gives

\[
16s=16t^2+24t+68,
\]

which is impossible modulo eight. The remaining odd values (t=3,5) are
short exact cases: (1) gives (s=13) when (t=3), and (s\in\{31,32\})
when (t=5); none satisfies (2).

For dyadic cores (M_k=2^{k+1}-1),

\[
M_{k+6}=64M_k+63.
\]

The absence of the obstruction at one of these cores gives the claimed
unit-bound disjunction through the previously verified arithmetic-to-weird
bridge.

## Counting exponents

Among (k,k+3,k+6), at least two satisfy (U). Otherwise two bad positions
would differ by three or six, contradicting one of the two separations.

In each block of nine exponents, the offsets 2, 5, and 8 already satisfy
the bound because (3\mid k+1). Each of the other triples

\[
\{0,3,6\},\qquad\{1,4,7\}
\]

contributes at least two more good offsets. Hence at least seven are good.
Taking complete blocks of nine proves (G(9m)\ge7m). A remaining block has
at most eight terms, giving (7L\le9G(L)+56) and lower density at least

\[
7/9.
\]

## A checked limitation on further extrapolation

The arithmetic obstruction can recur at a larger separation. The module
also certifies

\[
M=462715481,\qquad t=773,
\]

and

\[
N=2^{18}(M+1)-1=121298087313407,\qquad u=49501,
\]

with both (\mathcal C(M)) and (\mathcal C(N)). These are exact integer
certificates, including both divisibilities and both near-cube intervals.

Here (M+1) is divisible by three, so the first core is **not dyadic**.
This is not a counterexample to the all-dyadic unit-bound conjecture, nor
an actual weird prime tuple. It shows why one cannot extrapolate the
general odd-core separation to every larger distance without an additional
argument. It does not show that the exponent-density estimate (7/9) is
optimal.

## Evidence and provenance

`NearCubeSpacing.lean` imports the frozen `NearCubeSuccessor.lean`, which
uses the original archive's `PrimeCoreAbundance.lean`. It adds the distance
six theorem, the actual weird-number disjunction, the finite counting
bound, and the explicit odd-core recurrence certificate. None of the
earlier Lean files was altered.

The classical weird-number framework is described in Iannucci's
[2015 paper](https://arxiv.org/abs/1504.02761). The immediate source of the
near-cube obstruction is the
[original research archive](https://github.com/user-attachments/files/35641872/weird470-research-2026-11-30.zip).
The focused novelty search did not locate an earlier matching separation
or exponent-density theorem; this is not an absolute-priority guarantee.

The complete source passed strict Lean 4.33.1 kernel validation. Its five
printed axiom audits list only `propext`, `Classical.choice`, and
`Quot.sound`. Exact hashes, options, pins, and scope are recorded in
`near-cube-spacing-audit.json`. This abundance result does not settle
either main part of Erdős problem 470.
