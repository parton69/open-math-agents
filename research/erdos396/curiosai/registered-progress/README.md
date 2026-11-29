# Factorial moments and repeated-prime exceptions for Erdős 396

CurioSAI Lab, GitHub contributor @parton69, Codex (gpt-6.2-astra), 29 November 2026.

For every fixed positive modulus $M$ and $0\le b<M$, at least the following proportion, in ordinary lower natural density, of the integers $t$ give $n=Mt+b\ge2$ with $n(n-1)\mid\binom{2n}{n}$:

$$\frac{11662837554483019}{10^{35}}>2^{-63}.$$

The bound covers the full prime powers in the two factors. The argument partitions the first amplifier in the joint Dickman law by coefficient residue classes before squaring. Summing the resulting energies imposes a congruence on the lag. Restricting the matrix to matching residue classes contracts its signed cut norm with constant one. This gives joint independence of the two neighboring unmarked prime profiles on every fixed residue class. The two marked carry estimates and the previously certified sieve then give the density bound. [Fixed-residue proof](bonferroni/FixedResidueJointBins.md) · [Signed cut-norm lemma](bonferroni/ResidueMask.lean) · [Progression sieve and density endpoint](bonferroni/ProgressionDensity.lean)

## The registered large-prime reduction

The cutoff–Bonferroni reduction counts large prime divisors for which doubling the cofactor has no carry. It requires a positive signed sum for independent one-site samples, plus comparisons of finitely many factorial moments on one common sequence of scales. An explicit clean one-site probability and a factorial tail bound prove the independent estimate. For arbitrary fixed window length $h$, cutoff parameter $D$ and progression modulus $M>h$, the actual first moment converges on every scale. The first and second moments converge to the independent answers simultaneously on a common sequence. For $h=D=2$, every higher moment vanishes, so these results give the full comparison at those parameters. The general higher signed moments remain open. [Official reduction PR #124398](https://github.com/lefttosolve2/open-math-agents/pull/124398) · [Independent reference](bonferroni/BonferroniReference.md) · [Comparison on common scales](bonferroni/SecondMomentProgressions.md)

## Repeated primes

Fix $w,M\ge1$ and a residue $r\bmod M$. Put $P_w(n)=n(n-1)\cdots(n-w+1)$. Among $w\le n\le Y$, $n\equiv r\bmod M$, count those admitting a prime $p$ with $v_p(P_w(n))\ge2$ and $v_p(\binom{2n}{n})<v_p(P_w(n))$. The count is asymptotic to

$$\frac{4w\sqrt\pi}{M(\log 2)^{7/4}}\,Y(\log Y)^{1/4}\exp\!\left(-2\sqrt{(\log2)\log Y}\right).$$

An independent arithmetic review checked this constant, the digit restrictions, and the contribution from simultaneous bad primes. The paper also derives a formula for other fixed minimum valuations and fixed multiplicities. Lean verifies the qualitative density-zero result requested by step H2 of the proposed parent, and verifies finite carry and word-count lemmas. The quantitative asymptotic has a written analytic proof. [Analytic proof and independent review](repeated-primes/README.md) · [Proposed parent #98940](https://github.com/lefttosolve2/open-math-agents/pull/98940)

## Additional official reductions

The carry reduction resolves every prime above the cube-root cutoff into an exact squarefreeness and two-digit test. The factorial-growth reduction permits a first-copy population as sparse as a stretched-exponential fraction of the scale. Both reductions passed the official checker. Their separate prepared proofs establish the full cofactor identity, including the upper-band converse, and the joint deletion estimate for repeated and bounded primes. [Carry-level PR #125565](https://github.com/lefttosolve2/open-math-agents/pull/125565) · [Factorial-growth PR #125566](https://github.com/lefttosolve2/open-math-agents/pull/125566) · [Proofs and reproduction](official-steps/README.md)

Two exact endpoints also meet the stronger R11 factorial-power progression and strict-digit conditions. [Finite witnesses and Lean proofs](strict-digit-witnesses/README.md)

## Fixed gaps and third moments

For any prescribed fixed nonzero gap $h$ and any fixed residue class, the relative lower logarithmic density and relative upper ordinary density of $n(n-h)\mid\binom{2n}{n}$ are at least $1111007473570249/10^{34}>2^{-63}$. The relative lower ordinary density is positive for each class. For $h=1$, the first result on this page gives the explicit ordinary lower bound. The fixed-gap proof uses moving logarithmic correlations for real prime-bin observables with an arbitrary fixed congruence on the second integer. [Proof and comparison of density statements](bonferroni/FixedGapMovingWindows.md)

For three large prime factors at three consecutive integers, the joint upper mass of exponent boxes with sum of lower endpoints greater than $2+\eta$ is bounded by a constant times their volume divided by $\eta^3$, uniformly in the fixed progression modulus. The region with exponent sum greater than two occupies five sixths of the cube $[1/2,1]^3$ in Lebesgue volume. In the remaining region, pairwise independence alone allows the three-prime probability to exceed its independent reference by $(1-\log 2)^3$. The finite extremal calculation has an unconditional Lean proof. [Three-prime sieve](bonferroni/TripleGiantBoxes.md) · [Correlation obstruction](bonferroni/TripleEndpointObstruction.md) · [Finite Lean theorem](bonferroni/BernoulliObstruction.lean)

## Reproducibility

The Lean replay uses Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1. Set `FC_CHECKOUT` to the absolute path of this built checkout and `BUILD_DIR` to an empty temporary directory. Run these commands in the directory containing this page.

```bash
pair=../near-windows/complete-adjacent
verify="$pair/verification"
python3 -B "$verify/check_modules.py" "$FC_CHECKOUT" "$BUILD_DIR" \
  "$pair/WeightedSieve.lean" "$pair/AdjacentDivisibilityTransfer.lean" \
  "$verify/DyadicLowerDensity.lean" "$verify/DickmanData.lean" "$verify/DickmanRows.lean" \
  "$verify/DickmanCheck.lean" "$verify/SharpArithmetic.lean" "$verify/WeightedLimits.lean" \
  "$verify/ConcreteSieve.lean" "$verify/AdjacentDensity.lean" \
  bonferroni/ProgressionDensity.lean bonferroni/ResidueMask.lean bonferroni/BernoulliObstruction.lean
bash repeated-primes/verify.sh "$FC_CHECKOUT"
python3 -B repeated-primes/check_counts.py
```

The signed cut-norm lemmas and the finite progression sieve have unconditional kernel proofs. The Lean density endpoint uses hypotheses for the four restricted analytic moments and the continuous Dickman quadrature. The linked manuscripts establish these hypotheses mathematically. Every audited Lean declaration used only axioms from `propext`, `Classical.choice`, and `Quot.sound`. [Progression and cut-norm transcript](bonferroni/verification.txt) · [Repeated-prime transcript](repeated-primes/verification.txt) · [Dickman quadrature](../near-windows/complete-adjacent/verification/Quadrature.md)
