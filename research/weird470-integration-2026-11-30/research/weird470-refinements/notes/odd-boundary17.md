# Exact semiperfect witnesses at the exponent-17 boundary

Prepared for Maurizio Parton, 30 November 2026.

## What the examples establish

The following two integers are odd, smaller than \(10^{21}\), and primitive
abundant in the strong sense that **every proper divisor is deficient**:

\[
\begin{aligned}
n_1&=588559703517797997645\\
   &=3^{17}\cdot5\cdot11\cdot67\cdot331\cdot1933^2,\\[3pt]
n_2&=746118080608592159775\\
   &=3^{17}\cdot5^2\cdot17\cdot131\cdot151\cdot829^2.
\end{aligned}
\]

Both have exactly six distinct prime factors, 3-adic valuation exactly 17,
and a repeated largest prime factor. They show that the absence theorem for
odd primitive abundant integers with these other conditions and 3-adic
valuation at least 18 cannot be extended to valuation at least 17.

**Both integers are semiperfect (Mathlib: `Nat.Pseudoperfect`) and hence neither
is weird.** The examples establish sharpness of the primitive-abundant
structural threshold. They are not counterexamples to an odd-weird exclusion
at valuation 17, and they are not odd weird numbers. No discovery or numerical
record claim is made for these integers.

## Short certificates of semiperfectness

For a positive integer \(n\), write \(E=\sigma(n)-2n\). If a set \(S\) of distinct
proper divisors sums to \(E\), its complement among all proper divisors sums to
\(n\). This gives a semiperfectness certificate without listing the much larger
complement explicitly.

For the first integer,

\[
\sigma(n_1)=1177119409828439960064,
\qquad E_1=2792843964774,
\]

and the eight proper divisors

\[
S_1=\{
2737519983405,\ 52875722295,\ 2367569655,\ 77503635,
2993895,\ 191367,\ 495,\ 27
\}
\]

sum exactly to \(E_1\). Its complement is a set of 855 proper divisors summing
to \(n_1\).

For the second integer,

\[
\sigma(n_2)=1492236162463657298688,
\qquad E_2=1246472979138,
\]

and the six proper divisors

\[
S_2=\{
1190799661725,\ 55157834925,\ 500998689,
14420349,\ 62175,\ 1275
\}
\]

sum exactly to \(E_2\). Its complement contains 1289 proper divisors and sums
to \(n_2\).

The formal proof checks the divisibility and strict proper-divisor inequality
for each displayed element, checks both finite sums, and proves the complement
identity abstractly. It does not enumerate the entire divisor set.

## Certificates of primitive abundance

It suffices to check the maximal proper divisors \(n/p\), one for each prime
\(p\mid n\). Every proper divisor divides some \(n/p\), and the abundancy index
\(\sigma(d)/d\) is nondecreasing under divisibility. The exact positive
deficiencies \(2(n/p)-\sigma(n/p)\) are:

| Integer | Removed prime \(p\) | Deficiency of \(n/p\) |
| --- | ---: | ---: |
| \(n_1\) | 3 | 1094619315294 |
| \(n_1\) | 5 | 39237313102379205714 |
| \(n_1\) | 11 | 8917571032684184718 |
| \(n_1\) | 67 | 258366817365024222 |
| \(n_1\) | 331 | 10711593952282638 |
| \(n_1\) | 1933 | 161447353218 |
| \(n_2\) | 3 | 2152323924138 |
| \(n_2\) | 5 | 9627329831116096422 |
| \(n_2\) | 17 | 4876588692899162334 |
| \(n_2\) | 131 | 86296321878858666 |
| \(n_2\) | 151 | 65015509454503506 |
| \(n_2\) | 829 | 2614568914710 |

Each divisor sum is obtained from the prime coordinates and multiplicativity;
the underlying prime-coordinate lemmas are reused from `OddHighExponent.Core`.
That file records the attribution to AndrewRegnier's accepted Left to Solve
proof and to the user's existing H4 proof. The deficient-index argument follows
the accepted `odd_weird_prime_div.R1.H1` proof and is credited in the source.

## Formalization

The module is `OddBoundary17.lean`, namespace `OddHighExponent.Boundary`.

| Result | First integer | Second integer |
| --- | --- | --- |
| Abundant | `abundant_one` | `abundant_two` |
| Every proper divisor deficient | `primitive_one` | `primitive_two` |
| Semiperfect | `pseudoperfect_one` | `pseudoperfect_two` |
| Not weird | `not_weird_one` | `not_weird_two` |
| Complete boundary specification | `boundary_example_one` | `boundary_example_two` |

The source compiled cleanly with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. The independent exact-statement audit
is `AuditOddBoundary17.lean`; it disables automatic implicit variables and
checks the full boundary specifications and both not-weird conclusions.
The audit also compiled successfully: all ten exported results and all three
statement guards depend only on `propext`, `Classical.choice`, and `Quot.sound`.
There are no proof admissions, custom axioms, or `native_decide` calls.

The build and audit commands were:

```text
lake env lean -M 2500 -j 1 -o .lake/build/lib/lean/OddBoundary17.olean OddBoundary17.lean
lake env lean -M 2500 -j 1 AuditOddBoundary17.lean
```

Verified source SHA-256:
`ee130245960781708ccaaee820f7f4b72b2c050ac238ae37a71db28c0d47cff7`.

An independent integer-only check also verified the two factorizations, every
listed divisor-sum identity, all twelve strict deficiencies, and both excess
subsets. This numerical check supplements the kernel proofs.
