> Historical checkpoint, superseded on 30 November 2026 by the fully verified classification in `odd-valuation17-classification.md`. The pending-work statements below describe the earlier exploration.

# Precise next step: the exponent-17 slice

The exponent-18 exclusion is now fully checked. A separate exact search at
threshold 17 gives a particularly small remaining classification problem.

For an odd primitive abundant number n < 10^21 with v3(n) >= 17, at least six
distinct primes, and a repeated largest prime, write n = 3^a m and S = sigma(m).
The necessary cofactor window is

```
0 < m < 7,743,524,375,140
4*m < 3*S
129,140,162*S < 172,186,884*m.
```

The exploratory exact search finds exactly three possible cofactors with at
least five distinct odd primes >= 5 and a repeated largest prime:

| m | Factorization | sigma(m) | n = 3^17 m |
|---:|:---|---:|---:|
| 4,557,526,410,415 | 5 * 11 * 67 * 331 * 1933^2 | 6,076,701,910,656 | 588,559,703,517,797,997,645 |
| 5,777,583,543,925 | 5^2 * 17 * 131 * 151 * 829^2 | 7,703,444,751,552 | 746,118,080,608,592,159,775 |
| 7,551,810,306,865 | 5 * 11 * 61 * 643 * 1871^2 | 10,069,080,412,608 | 975,242,013,973,626,118,995 |

The first two are already formally certified primitive abundant and
pseudoperfect in `OddBoundary17.lean`. The third is deficient: its divisor sum
is 1,950,484,023,581,916,356,352 and its positive deficiency is
4,365,335,881,638. The third numerical deficiency is independently computed
exactly but has not yet been formalized.

## Sound proposed certificate extension

Keep the existing cofactor-window search and its bounds. Let the exceptional
set consist of these three values of m. Define the rejected predicate to mean
that the window holds and m is outside that set. Add a proved terminal rule:
when no prime factors remain and the current product belongs to the exceptional
set, the rejected predicate is impossible. All old size, index, prime-splitting,
exponent-splitting, and interval-jump rules remain valid after projecting to the
window part of the rejected predicate.

The resulting checked certificate would prove that every admissible cofactor
belongs to the three-element set. Under the target primitive-weird hypotheses,
the already checked exponent-18 theorem first forces a = 17. The three
classified cases are then contradicted by the two existing non-weird
certificates and the third number's deficiency.

The exact search-tree preview has 279,528 states and would use 924 chunks in
116 modules at the current partition size. That is about 1.8 times the state
count of the exponent-18 proof; a comparable straightforward kernel check is
likely to require roughly twice its time. This estimate is not a verification.

The independent C++ output is in `windows17.txt`, and the Python tree preview
is recorded in `certificate17_preview_stats.json`. The preview treats the
three exceptional leaves as accepted only for measuring the future certificate;
it is not an exclusion proof and has not been used to claim a formal theorem.

## Scope

The prospective conclusion is the exclusion of primitive weird numbers in
this slice with v3 >= 17. It cannot be strengthened to the absence of primitive
abundant numbers: the first two classified integers disprove that assertion.
It also does not immediately exclude every nonprimitive weird number with high
v3, because passage to a minimal weird divisor can change the valuation and
the largest-prime multiplicity.
