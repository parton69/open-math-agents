# Prepared continuation comment — not posted

Post only after the complete source branch is published. Insert its returned
immutable commit URL in place of `SOURCE_COMMIT_URL` before posting.

---

## Kernel-checked research continuation

For a weird number `n=2^k p q`, where `k≥1` and `p<q` are distinct odd primes,
put `M=2^(k+1)-1`, `d=p-M`, and use the integer excess `E=σ(n)-2n`.

The main new theorem, with no condition comparing `E` and `q`, is

**`E² < Mpq = 2n-pq < 2n`.**

It is proved in `SquareRootAbundance.lean`, both for the underlying
forbidden-divisor-block arithmetic model and for actual `Nat.Weird` numbers.
A fully Lucas-certified 51-digit primitive weird number satisfies
`1999n < 1000E² < 2000n`. The normalized coefficient one is optimal in the
arithmetic model even for cores `M=2^(3m)-1`; this sharpness theorem does not
assert primality of both factors or asymptotic optimality among actual weirds.

Further verified refinements include:

1. When `E≥q`,
   `368484741360099 E³ < 388697347592000 M⁵` for actual prime tuples.
   The non-strict arithmetic coefficient
   `C_*=388697347592000/368484741360099` is optimal in the unrestricted
   divisor-block model. Its unique equality tuple is
   `(M,d,p,q,E)=(819,82,901,8119,72980)`. Since `901=17·53`, equality is
   impossible for actual prime tuples. No actual-weird supremum is claimed.
2. In that same regime, `E³≥M⁵` requires a divisor `t|M` satisfying
   `t³+t²+t≤M` and `M²<(t(t+1))³`, with `2≤t<M`.
   Consequently `E³<M⁵` if `M` is prime, a prime power, or `x³-1` for
   `x≥2`. For actual weirds this includes `3|(k+1)`. Coefficient one is
   optimal in the arithmetic dyadic cube-minus-one subclass; it is not
   asserted sharp for the separate prime-core subclasses.
3. If `p≠M+2`, then `5E<M(M+5)`, in particular whenever `k+1` is not a
   power of two.
4. If `d(d-2)≤M`, then `E<q`; in that elementary regime,
   `(d+1)E<M(M+d+1)`.
5. If `C_*r³≤M` and `rE≥M²`, then `E<q` and `d<r`.
   For `k≥7`, `4|(k+1)`, and `p=M+4`, an additional primality argument gives
   `5E≤M²-21M-110`.

The package also supplies explicit exponent progressions with arbitrarily
small quadratic coefficients, constructive primitive-weird residue families,
and dyadic arithmetic families at the `M^(5/3)` scale.

Separately, a refinement of the existing Melfi argument proves
`Set.Infinite Erdos470.PrimitiveWeird` under eventual prime gaps
`g(P)<c√P`, for any `c>0` with `6c²<1`, including `c=2/5`.
The prime-gap premise remains unproved. We explicitly credit Melfi and the
accepted `@biondadave` arithmetic criterion reused in this argument.

Source, exact theorem signatures, proof notes, reproducible computations and
hashes: SOURCE_COMMIT_URL.

All principal declarations have explicit type guards and axiom audits using
only `propext`, `Classical.choice`, and `Quot.sound`, with pinned Lean 4.33.1
and Mathlib dependencies. There are no proof admissions or native-decision
shortcuts. The original Iannucci source has been retained unchanged.

The primary-source review did not locate prior formulations of the main new
abundance bounds. Independent prior-art and mathematical review is requested;
no exhaustive novelty, numerical record, or solution of either open part of
Erdős 470 is claimed.

Contributor: @parton69. Research and formalization with ChatGPT, 30 November 2026.
