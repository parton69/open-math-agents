# Erdős 470: catalogue integration and research continuation

This checkpoint preserves the previously published 442-file research package,
the new mathematical refinements, the new sharp cofactor theorem, and the
separate catalogue submissions. See STATUS.json for the publication state.

## Verified new research

For the abundance statements, n=2^k p q is weird, k≥1, p<q are distinct odd
primes, M=2^(k+1)-1, and E=σ(n)-2n is the integer excess. Primitive abundant
means abundant with every proper divisor deficient.

1. A conditional infinitude criterion under eventual consecutive prime gaps
   6g(g-2)≤p. The unproved prime-distribution premise is separated from a proved
   dyadic arithmetic lemma. The leading constant is 1/sqrt(6).
2. In the high-excess regime E≥q, the actual weird-number bound
   (E³-M⁵)³<M¹⁴ and the integral refinement (r+2)E³<(r+3)M⁵ for r≥1, r³≤M.
   Sharpness of the remainder is proved in the unrestricted arithmetic model,
   not among actual prime weird numbers.
3. For the uniform high-excess unit-cubic property U(k), at least seven of
   every aligned nine exponents are good. The finite estimate is
   7L≤9·#{k<L:U(k)}+56. This is a density of exponents, not of weird integers.
4. The exact minimum 3-free cofactor for odd primitive abundant numbers with
   v₃≥15, at least six prime factors, and a repeated largest prime is
   162668858035. Equality has one primitive-abundant representative, which is
   pseudoperfect. A valuation-14 counterexample proves the threshold sharp.
5. A further paper theorem proves that the exceptional exponents for U have
   upper Banach density zero: the good exponents have density one, uniformly
   over translated long intervals. The elementary bounded-cubic reduction,
   the bridge to actual weird numbers, the complete counting implication,
   the distinct-root condition, and the specialization of a general polynomial
   pure-power-value finiteness theorem are checked in Lean. The only external mathematical input is the published
   polynomial S-part theorem of Bugeaud--Evertse--Gyory (Theorem 2.2,
   arXiv:1708.08290). That input is not yet formalized here: the final Lean
   theorem retains PolynomialPowerValueFiniteness as an explicit parameter. It does not
   assert an unconditionally kernel-checked density-one theorem.
6. An exact integer computation checks every M=2^m-1 for 1≤m≤10000
   and finds no necessary near-cube obstruction. Integer cube-root brackets
   are checked for every exponent. This is finite computational evidence;
   no Lean certificate or infinite nonexistence conclusion is claimed for
   this scan. Its code, data and reproducibility note are included.

Complete statements, proofs, prior-art qualifications, dependency pins,
source hashes, logs and axiom audits are supplied beside the sources. The
only theorem axioms in the completed audits are propext, Classical.choice,
and Quot.sound. No odd-weird numerical exclusion record is claimed.

## Catalogue submissions

The two one-file reductions are under catalogue-submissions/reductions.
They must be submitted in separate PRs. Their bodies are prepared separately.
The child proofs under awaiting-parent-merge must not be filed early. The
submissions are intentionally outside the archive's research code directory;
this archive itself is not a one-file scientific PR.

The original endpoint gate result is retained as historical evidence. The
current, strictly stronger endpoint source passed its separately named
endpoint-shifted-verdict.json official gate. A failed prerequisite build is
an environment fault and is not reported as acceptance. Consult the JSON
verdicts and STATUS.json for the separate odd reduction.

The compact odd child is 507,400 bytes, below the unchanged 512 KiB cap.
Its complete exact-target development harness passed in 1,264.35 seconds,
including every certificate block, classification and final theorem; the
axiom reports contain only the standard three axioms. Peak RSS was
6,388,492 KB. The full platform import and official gate remain to be checked,
so this result is not described as official resource acceptance. See
COMPACT_VALIDATION.json and the compact-classification reproducibility bundle.

## Reproduce the analytic continuation

Use the pinned environment described in research/weird470-refinements/README.md.
Run the following inside its lean directory, after fetching the pinned cache:

```bash
lake build PrimeCoreAbundance
for module in OddDyadicScales TransitionDyadicScales AsymptoticCubic AsymptoticSharpness NearCubeSuccessor NearCubeSpacing DyadicPairPolynomial DyadicPairPolynomialBridge ThinShiftDensity DensityOneReduction UniformDensityOne CubicDistinctRoots IntegerCubicRoots CubicPowerFinitenessBridge; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -j1 -M4500 -o ".lake/build/lib/lean/$module.olean" "$module.lean"
done
```

The same commands with per-module logs and axiom checks are provided in
research/weird470-refinements/verify-continuation.sh. The archived
build_light.py and build_roots.py document the exact original workspace runs; they contain the
original absolute paths, so use the portable script for a new checkout.

Each new source includes the audited declarations. The A15 package has its own
portable serial recheck script and exact certificate-regeneration instructions
in research/weird470-cofactor15/README.md. The new analytic and A15 artifacts
are research results; their existence does not manufacture a solved catalogue
leaf where the platform has no corresponding statement.

Contributor: Maurizio Parton (@parton69), research and formalization with
ChatGPT. The work preserves the attribution and license of the original
package and of the accepted parent reductions.
