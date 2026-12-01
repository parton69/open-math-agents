# Focused novelty audit: cofactor minimum and high-abundance bounds

Date: 2026-11-30. This is a focused comparison with primary sources, not an
exhaustive certification of priority. Exact-number searches and searches for
the distinctive exponents and inequalities found no matching published theorem
in the indexed material examined. Search nonappearance alone cannot establish
novelty, particularly for computational PAN data that may not be indexed.

## 1. Sharp minimum after removing the full power of three

The certified theorem concerns odd integers n satisfying all of the following:
n is abundant; every proper divisor is deficient; n has at least six distinct
prime factors; v3(n) is at least 15; and its largest prime factor has exponent at
least two. It proves that the least possible value of n/3^v3(n) is
162668858035. Equality has the unique primitive abundant representative
7002360947221253235 = 3^16 * 5 * 17 * 23 * 257 * 569^2, which is pseudoperfect.
An explicit primitive abundant example at valuation 14 has smaller cofactor,
so 15 is the optimal threshold for this assertion. No upper bound on n occurs
in the theorem.

The closest sources examined are:

| Primary source | Relevant existing result | Comparison |
| --- | --- | --- |
| Fang (2022), Theorems 1.1 and 1.2 | No odd weird number below 10^21; none below 10^28 with abundance below 10^14. | Both numerical witnesses are within those prior search ranges. Their pseudoperfectness is not a new exclusion record. The unbounded structural cofactor minimum is a different statement. |
| Amato–Hasler–Melfi–Parton (2019), abstract, Introduction and Section 2 | Algorithms for PAN with fixed total prime-factor multiplicity; published exhaustive ranges through Ω = 6, counts through Ω = 7 and odd counts through Ω = 8; structural primitivity criteria. | The equality and threshold-counterexample have Ω = 22 and 20. The generic factorization search and prime-quotient method have prior precedent and are not claimed as new. |
| Liddy (2018), institutional abstract | Algorithm organized by distinct prime count, with an announced investigation of six distinct prime divisors. | This is directly relevant to both witnesses, each having six distinct primes. Full comparison with its numerical output is outstanding; the downloadable thesis returned HTTP 403 in this session. |
| Cohen (1983), Theorem 1 and Remark 1 | Bounds and criteria for primitive abundance using prime-power components. | The narrow abundance window used by the certificate follows this classical type of primitivity argument. The claimed contribution is the exact certified minimum and sharp threshold, not the underlying general criterion. |

Recommended publication wording: **“We give a Lean-verified sharp cofactor
minimum for a specified high-valuation class of odd primitive abundant
integers, with a unique equality case and an optimal valuation threshold.”**
Do not call either witness a newly discovered integer, and do not claim a new
global lower bound for odd weird numbers. Mathematical priority for the exact
minimum remains provisional until a fuller comparison with existing PAN data.

## 2. High-abundance cubic bound and remainder

Here n = 2^k*p*q is weird, k is at least 1, p < q are distinct odd primes,
M = 2^(k+1)-1 and E = sigma(n)-2n. The new results assume E >= q. They prove

    (E^3 - M^5)^3 < M^14,

and, for integer r >= 1 with r^3 <= M,

    (r+2)*E^3 < (r+3)*M^5.

These imply an explicit approach to E^3/M^5 <= 1 as M grows. Sharpness of the
leading coefficient and remainder order was established in the unrestricted
integer block-representation model used by the proof. The sharpness family is
not asserted to have prime p, q or a dyadic value of M, so it does not prove
sharpness among actual weird numbers.

Iannucci (2015), Section 3, equations (5) and (6), respectively gives
M < E < M(M+1) and conjectures E < (M+1)(M+2)/3. These are quadratic bounds
for all weird numbers of that form. The present assertion has different,
stronger high-abundance hypotheses and a smaller asymptotic exponent.

Cohen (1983), Theorem 1(ii), bounds the excess of a primitive abundant n by
2n divided by its largest prime-power component. In the present setting that
component is q, giving E < (M+1)*p < 2M(M+1). This direct specialization is
quadratic; it is not the new high-abundance cubic statement. This comparison
is an inference from Cohen's theorem and Iannucci's M < p < 2M.

No matching E^3/M^5 estimate, explicit degree-14 remainder, or associated
block-representation sharpness family was located in the examined primary
papers or focused searches. It is reasonable to describe this as a candidate
new mathematical refinement with a checked Lean proof, while qualifying the
priority claim.

## 3. At least seven ninths of exponents satisfy the strict cubic bound

Let U(k) mean that every actual weird tuple at exponent k satisfying the
preceding high-abundance hypotheses has E^3 < M^5. The first new argument proves
U(k) or U(k+3), at least four U-exponents in every six-exponent block, and

    2L <= 3 * #{k < L : U(k)} + 10.

A subsequent checked refinement also proves U(k) or U(k+6), at least seven
U-exponents in every block of nine consecutive exponents starting at a multiple
of nine, and the explicit finite estimate

    7L <= 9 * #{k < L : U(k)} + 56.

Thus the set of good exponents has lower density at least 7/9. This counts
exponents, not integers or weird tuples, and permits U(k) to hold vacuously
where no qualifying tuple exists. The arguments separate the necessary
near-cube obstructions for M and 8M+7, and for odd M and 64M+63. They extend
the earlier archive's good residue class 3 dividing k+1. The second separation
uses the congruence 16s-63=(4t+1)l. No optimality claim for 7/9 is made.

Benkoski–Erdős (1974) prove positive density of weird integers. That result
concerns a different population and is not the present uniform exponent-density
bound. No matching near-cube separation or 2/3 or 7/9 good-exponent statement was
located in the examined literature. This is also a candidate new refinement,
subject to the same limited-search qualification.

The strengthened formal result is in `NearCubeSpacing.lean`, checked with
exit code zero and only the three standard axioms. Its source SHA256 is
`147a080a8ac900656497558989fa91050ea158c084fec16d95f6bf80a895b24f`.

## Primary references and inspection scope

1. D. E. Iannucci, *On primitive weird numbers of the form 2^k pq* (2015),
   Section 3, equations (3)–(6), paper page 3.
   https://arxiv.org/abs/1504.02761 ; https://arxiv.org/pdf/1504.02761 .
2. W. Fang, *Searching on the boundary of abundance for odd weird numbers*
   (2022), Theorems 1.1–1.2, paper page 2; search construction in Sections 2–3.
   https://arxiv.org/abs/2207.12906 ; https://arxiv.org/pdf/2207.12906 .
3. G. Amato, M. F. Hasler, G. Melfi and M. Parton, *Primitive abundant and
   weird numbers with many prime factors*, Journal of Number Theory 201 (2019),
   436–459; author manuscript, abstract, Introduction and Section 2.
   https://www.sci.unich.it/~amato/papers/jnt2019.pdf .
4. J. Liddy, *An algorithm to determine all odd primitive abundant numbers
   with d prime divisors* (2018), Williams Honors College, Honors Research
   Projects 728. Institutional abstract inspected; full thesis unavailable
   through the retrieved download link in this session.
   https://ideaexchange.uakron.edu/honors_research_projects/728/ .
5. G. L. Cohen, *On primitive abundant numbers*, Journal of the Australian
   Mathematical Society, Series A 34 (1983), 123–137, Theorem 1 and Remark 1,
   pp. 124–125. DOI: https://doi.org/10.1017/S1446788700019819 .
6. S. J. Benkoski and P. Erdős, *On Weird and Pseudoperfect Numbers*,
   Mathematics of Computation 28 (1974), 617–623.
   https://www.renyi.hu/~p_erdos/1974-24.pdf .

The already published formal archive and accepted Left to Solve reductions
are prior work too. In particular, the coefficient 2/5 prime-gap route already
appears in the accepted Koa Okano reduction; it must not be presented as a new
consequence of the current refinement. The endpoint 1/sqrt(6) route and its
dyadic-floor recurrence are documented separately by the integration team.
