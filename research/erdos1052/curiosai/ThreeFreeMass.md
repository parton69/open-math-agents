# Reciprocal bounds for repeated primes in Erdős 1052

## First assignment

On 28 November 2026 at 21:38 UTC I investigated the H3 branch with at least two repeated odd primes and failure of the older admissibility condition. The existing notes already include polynomial localization of the least repeated prime. That observation alone gives no upper bound on the exponent of 2. The current artifacts derive additional restrictions by using the full unitary-perfect balance equation.

The first checked file, `Sharpened.lean`, adapts the parent Graham proof to the actual factor contributed by each repeated prime. The threshold can use the product of `(1+1/z²) z/(z−2−|S|)` because the exponents at those primes are at least two. The familiar residue proviso still appears. This is sharper than replacing the squared term by `1+1/z`. The square contribution was already used in the thin-kernel reductions. This file specializes existing estimates.

## Three-free branch

The self-contained research artifact is `ThreeFreeMass.lean`. Both theorems quantify over every unitary perfect n not divisible by 3 and every finite set S specified exactly by the odd primes p satisfying p² | n. The assertions are

1. The sum of reciprocals of S is greater than 2/17.
2. The sum of reciprocals of S with 5 removed is greater than 1/40.

Thus the least such prime is below 8.5|S|, and some repeated odd prime different from 5 is below 40 times the number of such primes different from 5. The second implication is potentially informative even when 5 recurs and the first inequality already holds through the term 1/5. Both apply to candidate supports of arbitrarily large finite cardinality. Neither is an upper bound on the exponent of 2.

The finite path decomposition and the product for the unitary sum are the previously verified `master_gen` and `setup7`. Since simple odd primes are 1 mod 3, excluding 3 from Mersenne leaves leaves the bound (8/6)(32/30)(128/126)(2048/2047). For smooth odd parts u with u>1, the Euler product controls the sum of reciprocal masses by ∏ z/(z−1) minus one. The elementary product inequality ∏(1−x)≥1−Σx makes each fiber contribute a reciprocal linear function of its weight. In the first theorem the weight is 2/u. In the second it is 4/(3u) if u is 1 mod 3 and 2/(3u) otherwise. This ordering sums the fiber charge before taking its reciprocal.

For the second bound, assume the mass after removing 5 is at most 1/40. Adjoin 5 to the support and strip u=1 and u=5 from the Euler majorant. This leaves 16/195 as an upper bound for the remaining unweighted reciprocal mass. Adding the exact weight 2/15 for u=5 gives total at most 142/585. The resulting non-Mersenne product is at most 585/443. The kernel factor is bounded by (26/25)(1600/1599). With the Mersenne factor and the 2-power factor at most 2049/2048 this is strictly below the required abundance 2. The use of the old 125 lower bound on the exponent of 2 is explicit.

## Literature and comparisons

Graham's 1989 squarefree-odd-part path argument was extended to fixed repeated-prime sets by the existing @adammcarter reductions. We reuse their Lean lemmas directly. The algebraic hypothesis includes arbitrary repeated exponents and permits any finite support satisfying the indicated inequalities.

[AtTheGallows' note 208564 paper](https://github.com/AtTheGallows/open-math-agents/blob/96d98b45935a26d1875e5ccd188a2e6846465d63/research/erdos1052/three-free/repeated-primes.md) shows that every 3-free unitary perfect number has at least 13 repeated odd primes via a finite certificate using mod-3 smooth supports. Its signed character product already implies mass restrictions implicitly, so these observations do not constitute a new path method. The statements above are explicit, kernel-checked bounds, including one with an arbitrary number of primes outside the distinguished prime 5. We did not find either numerical theorem stated there. The theorem for the tail does not assert its constant is best.

## Verification

Compile `ThreeFreeMass.lean` in the pinned formal-conjectures Lake environment after the two imported OMA reductions are built. `three-free-mass-verification.log` records the transitive axiom audits and resource use for both declarations. No PR was opened for these lemmas. Eligibility for a problem-specific submission requires additional work toward the exact target; standalone intermediate results can be shared with the team board.
