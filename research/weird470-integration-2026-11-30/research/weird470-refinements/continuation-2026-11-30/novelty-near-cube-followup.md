# Focused prior-art check: dyadic near-cube divisors and exponent density

Date: 2026-12-01. This is a deliberately bounded follow-up search, not an
exhaustive bibliography or a certificate of mathematical priority.

## Questions checked

The arithmetic condition is the existence of an integer `t` for
`M=2^m−1` satisfying

\[
t=\lfloor\sqrt[3]{M}\rfloor,\qquad 2\le t<M,\qquad t\mid M,
\qquad t^3+t^2+t\le M,\qquad M^2<[t(t+1)]^3.
\]

The exponent-density assertion under review says that the exponents `k` for
which some weird `2^k p q`, with distinct odd primes `p<q` and excess
`E=σ(2^k p q)−2(2^k p q)≥q`, violates

\[
E^3<(2^{k+1}-1)^5
\]

form a set of upper Banach density zero. Equivalently, almost every exponent,
uniformly over translated sufficiently long intervals, has the stated bound
for every eligible prime pair. This population is different from the set of
weird integers themselves.

## Result of the bounded search

I did **not** locate an explicit earlier statement of this exact near-cube
divisor condition, its absence on the tested dyadic range, or this exact
high-excess weird-exponent density theorem in the searches and primary texts
listed below. That finding supports presenting the bounded-cubic reduction
and its application as a proposed new contribution. It does not prove that
the contribution is new or exclude an equivalent result under other
terminology.

The general polynomial S-part finiteness input is established prior work and
must be credited. The rounded cube-root sequence is also already catalogued.
The finite computation through `m=10000` should not be advertised as a record.

## Primary sources inspected

### 1. Iannucci: the directly relevant weird-number family

Douglas E. Iannucci, *On primitive weird numbers of the form 2^k pq* (2015).

- Primary record: https://arxiv.org/abs/1504.02761
- Primary text inspected: https://arxiv.org/pdf/1504.02761
- Relevant locations: Sections 2–3, especially equations (1)–(6); the
  introduction's density reference; Section 4's construction and primality
  tests.

The paper uses `M=2^(k+1)−1`, the same excess identity, and the quadratic bound
`M<E<M(M+1)`. It conjectures the improved quadratic upper bound
`E<(M+1)(M+2)/3`. Its density discussion refers to the positive density of
weird integers. I did not find the near-cube divisor window, a bound with the
`M^(5/3)` scale on almost all exponents, or an S-part argument in the inspected
theoretical sections. The appearance of a one-third power in its primality
test is a different criterion involving a factor of `n+1`.

### 2. Benkoski–Erdős: distinguish the existing density theorem

S. J. Benkoski and P. Erdős, *On Weird and Pseudoperfect Numbers*, Mathematics
of Computation 28 (1974), 617–623.

- Primary author archive: https://www.renyi.hu/~p_erdos/1974-24.pdf
- Relevant location: Theorem 5, printed page 622, and the surrounding argument.

Their theorem establishes positive density for weird integers, including a
positive-density family of weird multiples of a fixed weird number. It does
not state that the exponents of `2^k p q` satisfying a universal high-excess
bound have density one. The populations, quantifiers and inequalities differ.
The near-cube obstruction criterion was not found in the inspected text.

### 3. Recent work on divisors of Mersenne numbers

Vjekoslav Kovač and Florian Luca, *On the number of divisors of Mersenne
numbers*, arXiv:2506.04883; the retrieved text was version 4, dated
3 February 2026.

- Primary record: https://arxiv.org/abs/2506.04883
- Primary text inspected: https://arxiv.org/pdf/2506.04883
- Relevant locations: abstract, introduction, and statements in Section 1.2.

The paper studies the summatory divisor count
`f(n)=sum_(k≤n) τ(2^k−1)` and its doubling ratio. It proves that the ratios are
unbounded and gives further conditional results. These are aggregate divisor
counts, rather than a divisor constrained to the narrow cube-root window
above. The retrieved text had no matches for “root” or “density”; this
keyword check was supplementary to reading the actual main statements, not
treated as proof that no related implication exists.

### 4. The rounded root sequence is already known

OEIS A017981 records powers of the cube root of 2 rounded upward:

- Primary sequence record: https://oeis.org/A017981

For integral `m≥0`, its value equals
`1+floor(cuberoot(2^m−1))`. The page includes an exact integer cube-root
implementation and a table. It therefore supplies prior art for the root
sequence and its exact computation. The viewed entry did not include the
specific divisibility-plus-window obstruction or the weird-number density
application. Our implementation and finite test do not claim a new root
algorithm or a new rounded-root sequence.

### 5. The established Diophantine input

Y. Bugeaud, J.-H. Evertse and K. Győry, *S-parts of values of univariate
polynomials, binary forms and decomposable forms at integral points*.

- Primary record: https://arxiv.org/abs/1708.08290
- Primary text: https://arxiv.org/pdf/1708.08290
- Exact input already checked in the independent review: Theorem 2.2,
  PDF page 3.

This is the classical theorem supplying the finiteness of pure-power values
for a fixed polynomial with at least two distinct roots. The proposed new
part is the finite family of cubics forced by two obstructed geometric cores,
and the resulting exponent-density application, not that finiteness theorem.

## Search record

The immediate follow-up used three targeted search queries:

```text
"weird numbers" "density one" abundance
"Mersenne" "divisors" "cube root"
"near-cube" divisors number theory
```

Earlier in the same scan task, the closely targeted checks included
`"cube root" "2^n-1" "divides"`, an OEIS-restricted rounded-root query, and
the initial exact index pattern of the cube-root divisor hits. They found
the rounded-root sequence but no matching obstruction result. Broad or
unrelated search hits were not used as mathematical sources.

The wording “near-cube” is not a reliable exhaustive search key: unrelated
sequences use it for numbers such as `p^3+2`. Older publications may express
the condition with different symbols, and a general Diophantine theorem
could imply a special case without mentioning weird numbers. Those are
remaining limits of this review.

## Publication wording and remaining formal boundary

A defensible statement is:

> In a focused search of the directly relevant weird-number literature and
> selected Mersenne-divisor literature, we found no previous explicit version
> of this bounded-cubic reduction or its high-excess exponent-density
> consequence. The argument uses the established polynomial S-part theorem
> of Bugeaud–Evertse–Győry. Priority remains subject to further review.

The latest algebra/interface addendum records that the root condition and
the specialization to the bounded cubic family have now been checked in
Lean. The general polynomial pure-power-value finiteness theorem remains an
explicit external parameter in Lean, while its paper application is proved
using the cited published result. No new axiom is declared. The finite
`m≤10000` scan remains computational evidence only.
