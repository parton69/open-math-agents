# Endpoint prime-gap criterion for primitive weird numbers

Research checkpoint, 30 November 2026. This is a new extension of the earlier
package's strict coefficient range; Lean validation is recorded separately.

## Proposed statement

If every sufficiently large pair of consecutive primes `p<q` satisfies

`6 (q-p)^2 ≤ p`,

then there are infinitely many primitive weird numbers. Equivalently, the
square-root coefficient `1/sqrt(6)` is included, rather than only coefficients
strictly below it. The prime-gap premise is still an unproved assumption.

## Proof

Melfi's accepted arithmetic criterion, formalized by @biondadave, says that
primes `X-a` and `X+b`, where `X=2^(k+2)`, give a primitive weird
`2^k (X-a)(X+b)` whenever `b+3<a` and `a(a+b)<X`.

For `X=4^j`, put `K=floor(sqrt(X/6))`. There are arbitrarily large `j` for which
`K` is odd. Indeed, the integer square-root bounds imply

`K_(j+1) ∈ {2 K_j, 2 K_j+1}`.

If all later values were even, they would satisfy exact doubling forever.
Since `3` does not divide `4^j`, the integer defect `4^j-6 K_j^2` is positive.
Under exact doubling it grows by a factor of four each step, whereas the
square-root upper bound says it is less than `12 K_j+6`, which grows only
by a factor of two. This is impossible.

Fix a sufficiently large one of these odd scales. At either even cut `x=X`
or `x=X-2K`, take the consecutive primes `P≤x<Q`. They exceed the threshold
in the prime-gap hypothesis if `j` is sufficiently large. Their gap `G=Q-P`
is even and satisfies

`6 G^2 ≤ P ≤ x ≤ X < 6(K+1)^2`.

Thus `G≤K`, and parity improves this to `G≤K-1`. Since the odd prime `P` lies
strictly below the even cut, `Q-x≤G-1≤K-2`.

Consequently there are primes `q=X+b` and `p=X-2K+t` with
`1≤b,t≤K-2`. Setting `a=2K-t` gives

`K+2≤a≤2K-1`, `b≤K-2`, `b+3<a`,

and

`a(a+b) ≤ (2K-1)(3K-3) = 6K^2-9K+3 < X`.

Apply the accepted Melfi criterion with `k=2j-2`. The unbounded exponents
give unbounded primitive weird numbers and hence infinitely many of them.

## Why the endpoint is not a corollary of the earlier result

An eventual bound with coefficient `1/sqrt(6)` does not imply any fixed
smaller coefficient. The earlier real-variable estimate needed a separation
`d>2c` and `d(d+c)<1`, forcing `6c^2<1`. The new argument supplies the strict
arithmetic margin at equality using the parity of prime gaps and an
unbounded subsequence of odd square-root floors.

This does not show that `1/sqrt(6)` is optimal for the infinitude problem.
It is the endpoint of the particular two-interval/Melfi estimate.

## Prior work and scope of novelty check

- Giuseppe Melfi, *On the conditional infiniteness of primitive weird numbers*,
  Journal of Number Theory 147 (2015), 508–514,
  DOI: 10.1016/j.jnt.2014.07.024.
  Author/university copy:
  https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content
  The published convenient coefficient is `1/10`.
- Accepted Left to Solve `parts.ii.R1.H1` proof by @biondadave supplies the
  stronger intermediate arithmetic criterion used here.
- Accepted `parts.ii.R1.H2.R1` reduction by @KoaOkano already proves the
  conditional coefficient `2/5` using integer prime-gap estimates. Its source
  was inspected from the current upstream clone; this improvement is credited.
- The earlier research package proves all `0<c` with `6c^2<1`.
- Focused primary-source searches on 30 November 2026 for primitive weird
  numbers and the coefficient `1/sqrt(6)` did not locate an earlier statement
  including the endpoint. This is not an exhaustive priority guarantee.

No unconditional prime-gap estimate of this strength is claimed. Neither open
part of Erdős 470 is solved by this conditional theorem.
