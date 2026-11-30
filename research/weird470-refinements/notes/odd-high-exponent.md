# A sharp high-3-adic exclusion for a class of odd primitive abundant numbers

> Historical verified stage. The completed [valuation-17 classification](odd-valuation17-classification.md) strengthens these structural conclusions. Its odd-weird corollary is already covered by Fang's size-and-excess region; see the [final novelty review](final-novelty-review-2026-11-30.md), Section 9.


Prepared for Maurizio Parton and Left to Solve, 30 November 2026.

## Statement

There is no positive integer $n$ satisfying all of the following conditions:

- $n$ is odd and $n<10^{21}$;
- $n$ is abundant and every proper divisor of $n$ is deficient;
- $n$ has at least six distinct prime factors;
- $v_3(n)\ge18$;
- the largest prime factor of $n$ occurs to exponent at least two.

The predicate about proper divisors is the strong, usual primitive-abundant
condition, not merely the absence of proper weird divisors. The theorem therefore
excludes all primitive abundant numbers in this slice, including pseudoperfect
ones. It strengthens the user's earlier H4 result, which had the threshold 20.

The threshold 18 is optimal for this particular absence statement: two explicit
primitive abundant numbers in the same slice have $v_3=17$. Both are
pseudoperfect. This result does not improve the known global lower bound
$10^{21}$ for odd weird numbers and does not settle their existence.

## Reduction to a short interval

Write $n=3^a m$, with $3\nmid m$, $a\ge18$, and $S=\sigma(m)$.
Abundance and deficiency of the proper divisor $n/3$ imply

\[
 2\cdot3^a m < \frac{3^{a+1}-1}{2}S,
 \qquad
 \frac{3^a-1}{2}S < 2\cdot3^{a-1}m.
\]

Consequently,

\[
 4m<3S,
 \qquad
 (3^{18}-1)S<4\cdot3^{17}m.
\]

The second inequality follows by decreasing $a$ to 18: the upper endpoint
$4\cdot3^{a-1}/(3^a-1)$ decreases with $a$. The bound on $n$ gives

\[
 0<m<\left\lceil\frac{10^{21}}{3^{18}}\right\rceil
       =2\,581\,174\,791\,714.
\]

Thus the cofactor lies in the exact rational window

\[
 \frac43<\frac{S}{m}<\frac{516\,560\,652}{387\,420\,488}.
\]

It has at least five distinct primes, all at least 5, and its largest prime is
repeated. The certificate proves that no such cofactor exists. In fact it uses
only these necessary conditions, which is why no subset-sum reasoning is
needed for this threshold.

## Finite, exact certificate

The formal checker reuses the mathematical architecture of the user's H4 proof
at [PR 149992](https://github.com/lefttosolve2/open-math-agents/pull/149992),
commit `1b81fbe61039251277bd4d4595c85d8e7bb724af`. The prime-coordinate and
divisor-sum helpers are attributed there to AndrewRegnier's accepted proof of
the at-most-five-primes case, PR 15985, commit
`7c8768a85c7ce49bcc48a7187455b9b0f8c516a7`.

A search state records the already chosen product and divisor sum, the next
possible odd prime, and the number of distinct primes still to choose. A power
state additionally records a minimum exponent. A branch is closed by one of
three independently proved inequalities:

1. The smallest possible remaining product exceeds the cofactor cap. The
   minimum product includes a second copy of the last prime.
2. The current divisor-sum ratio already reaches the upper window endpoint.
   Adding more prime-power factors cannot reduce that ratio.
3. Even the product of limiting prime-power ratios $p/(p-1)$, at the smallest
   possible remaining odd bases, cannot exceed $4/3$.

Other nodes split between skipping a candidate prime and taking it, or between
fixing an exponent and increasing it. A proved jump rule skips a complete
interval of bases whose minimum prime-power ratio already overshoots the upper
endpoint. These are covering arguments; no empirical sample is used as a proof.

The new certificate has 155,088 states and 517 chunks, organized into 65 small
Lean modules to release transient kernel-reduction memory between batches.
It explicitly covers
five through ten distinct cofactor primes. Eleven or more are excluded by the
minimum product alone. The cutoff 11 is essential: the old cutoff 10 used for
the exponent-20 result is not justified by the weaker odd-base product bound
at exponent 18.

Every chunk is checked by `decide +kernel` and then passed to the proved
`checkCertificate_sound`. Solved-state references contain and compare the full
state, including both its product and its divisor sum. The Python generator
and the separate C++ exploratory enumeration are untrusted aids. The final
statement is about `Nat.Abundant`, `Nat.Deficient`, `Nat.factorization`, and
`Nat.primeFactors` in Mathlib.

The source module is `OddHighExponent.lean`, namespace `OddHighExponent`.
Its main theorem is `no_odd_primitive_abundant_high_three`. The theorem
`high_three_repeated_largest_impossible` also provides the old H4-style
parameterization $n=bq^{j+2}$, now with $v_3(b)\ge18$.

## Exact boundary examples at exponent 17

The following factorizations have six distinct primes and a repeated largest
prime:

\[
\begin{aligned}
 N_1&=588\,559\,703\,517\,797\,997\,645\\
    &=3^{17}\cdot5\cdot11\cdot67\cdot331\cdot1933^2,\\
 N_2&=746\,118\,080\,608\,592\,159\,775\\
    &=3^{17}\cdot5^2\cdot17\cdot131\cdot151\cdot829^2.
\end{aligned}
\]

Their excesses are respectively

\[
 \sigma(N_1)-2N_1=2\,792\,843\,964\,774>0,
 \qquad
 \sigma(N_2)-2N_2=1\,246\,472\,979\,138>0.
\]

For each prime $p\mid N_i$, the table gives the positive deficiency
$2(N_i/p)-\sigma(N_i/p)$. Every proper divisor divides at least one $N_i/p$,
and the abundancy ratio is nondecreasing under divisibility. These six checks
therefore prove that every proper divisor is deficient.

| Prime removed | Deficiency for $N_1/p$ | Prime removed | Deficiency for $N_2/p$ |
|---:|---:|---:|---:|
| 3 | 1,094,619,315,294 | 3 | 2,152,323,924,138 |
| 5 | 39,237,313,102,379,205,714 | 5 | 9,627,329,831,116,096,422 |
| 11 | 8,917,571,032,684,184,718 | 17 | 4,876,588,692,899,162,334 |
| 67 | 258,366,817,365,024,222 | 131 | 86,296,321,878,858,666 |
| 331 | 10,711,593,952,282,638 | 151 | 65,015,509,454,503,506 |
| 1933 | 161,447,353,218 | 829 | 2,614,568,914,710 |

These examples are not odd weird numbers. Their excesses are sums of distinct
proper divisors. The complementary subsets of proper divisors consequently
sum to the number itself. Explicit excess subsets are:

\[
\begin{aligned}
E_1={}&2\,737\,519\,983\,405+52\,875\,722\,295
 +2\,367\,569\,655+77\,503\,635\\
 &+2\,993\,895+191\,367+495+27,\\
E_2={}&1\,190\,799\,661\,725+55\,157\,834\,925
 +500\,998\,689+14\,420\,349+62\,175+1\,275.
\end{aligned}
\]

The exact factorizations, divisor sums, maximal-divisor checks, and subset
witnesses are also saved as machine-readable JSON. They establish the precise
obstruction to lowering a pure primitive-abundant exclusion below 18; lowering
an odd-weird exclusion could still be possible by certifying pseudoperfectness
of the remaining primitive abundant numbers.

## Scope and novelty

The relevant prior works include Jacob Liddy's 2018 honors thesis,
[An algorithm to determine all odd primitive abundant numbers with d prime divisors](https://ideaexchange.uakron.edu/honors_research_projects/728/),
whose official abstract states that every odd weird number has at least six
distinct prime factors. Jeffrey Riedl is the research sponsor on that thesis
record. The other central reference is Wenjie Fang's 2022 paper
[Searching on the boundary of abundance for odd weird numbers](https://arxiv.org/abs/2207.12906),
which excludes odd weird numbers below $10^{21}$. The present claim concerns the narrower
class of primitive abundant numbers and improves the user's explicit H4
threshold. A focused check of those sources did not locate this sharp
high-3-adic statement. This supports presenting it as a certified structural
refinement; it does not justify an unconditional historical priority claim
over every unpublished enumeration.

The original H4 submission is left unchanged. The strengthened theorem is a
separate reusable research module.

The two boundary examples are formalized independently in `OddBoundary17.lean`.
The theorems `OddHighExponent.Boundary.boundary_example_one` and
`boundary_example_two` certify their complete primitive-abundant specifications,
and `not_weird_one` and `not_weird_two` certify their non-weirdness. Their axiom
audit reports only Mathlib's standard logical axioms.

## Reproduction

The source package uses Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. In a project with those dependencies,
the following commands regenerate the certificate modules and check them in
dependency order:

```sh
python3 generate_certificate.py --module-directory /path/to/project/OddHighExponent
python3 check_modules.py --project-directory /path/to/project --memory 4500
```

The `Core.lean` soundness proof and the top-level `OddHighExponent.lean` are
maintained source files, not generated certificates. The generator supplies
`Certificate000.lean` through `Certificate064.lean`. If the Lean toolchain is
not already on `PATH`, pass `--lean-bin /path/to/lean-4.33.1-linux/bin` to the
checking script. The scripts record exact state counts, module timings,
successful or failed exit codes, and peak resident memory.

## Verification record

All 67 proof modules (the core, 65 certificate modules, and the final bridge)
compiled successfully. The successful checking steps took 1,191.9 seconds in
total; the maximum recorded resident memory was 4,260,668 KiB, approximately
4.06 GiB. The separate final audit took 2.99 seconds.

All eleven audited declarations reported only `propext`, `Classical.choice`,
and `Quot.sound`. Two additional exact statement guards passed: one states the
main theorem directly using the standard divisor sums and factorization data;
the other verifies compatibility with the original exponent-20 H4 hypotheses.
There are no admissions, custom axioms, or `native_decide` calls in the proof.

The complete source manifest, including the audit file, contains 68 files and
911,025 bytes. The main theorem file has SHA-256
`e5b464e2523a374015b1b7e5f63b44f1fa84994f6f3a3fc64229061e9ce4f584`.
