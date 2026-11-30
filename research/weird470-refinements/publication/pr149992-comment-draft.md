# Prepared H4 continuation comment — not posted

Post only after publishing the complete new source branch and replacing
`SOURCE_COMMIT_URL` with its returned immutable commit URL. The original PR,
whose official checker has already accepted the submitted proof, is unchanged.

---

## Exact primitive-abundant classification and formal continuation

The high-valuation program has now produced a complete kernel-checked
classification in a cofactor window, not just a stronger finite-size exclusion.

Here primitive abundant means abundant with every proper divisor deficient.
Let `n` be odd and primitive abundant, with at least six distinct prime factors
and its largest prime factor repeated. Set `a=v_3(n)` and `m=n/3^a`.

**For `a≥17` and `m<7743524375140`, the complete list is:**

- `588559703517797997645 = 3^17·5·11·67·331·1933²`;
- `746118080608592159775 = 3^17·5²·17·131·151·829²`;
- `8777178125762635070955 = 3^19·5·11·61·643·1871²`.

The converse is verified, with no absolute upper bound on `n` assumed. All
three numbers are certified primitive abundant and pseudoperfect, with explicit
complementary excess subsets; none is weird. No numerical discovery or priority
claim is made for these examples.

For the same structural class with `a≥18`, the sharp cofactor bound is

**`m≥7551810306865`, with equality exactly at the third number.**

This is a minimum cofactor, not an assertion of minimum total size. If `a≥18`
and `a≠19`, the stronger bound `m≥7743524375140` holds. The larger cofactor
bound also holds already at `a≥17` when there are at least seven distinct
prime factors. The corresponding primitive-abundant class is absent below
`3·10^21` at `a≥18`, and below `27·10^21` at `a≥20`.

In particular, the original `n<10^21` H4 slice is empty already at `v_3≥18`.
The two valuation-17 examples show that 18 is optimal for this pure
primitive-abundant absence assertion. The earlier exponent-18 certificate is
retained as an independently verified stage of the argument.

The final valuation-17 certificate has 279,528 states and 1,539 chunks in
193 certificate modules; all 201 new modules and 44 declaration audits, including 9 exact
statement guards, passed. The generator is untrusted: Lean proves checker
soundness and checks every certificate. The only theorem axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

A separate bridge to the usual primitive-weird definition gives
`n≥7743524375140·3^v_3(n)` for odd primitive weirds satisfying the same
factor hypotheses and `v_3≥17`. **This odd-weird exclusion is already covered
numerically by Fang's Theorem 1.2** (arXiv:2207.12906): the entire primitive-
abundant cofactor window lies inside `n<2.4·10^26`, `E<1.033·10^13`, hence
inside Fang's region `n<10^28`, `E<10^14`.

The contribution is therefore the explicit three-number primitive-abundant
classification, the sharp cofactor bound and equality case, and independent
Lean certification. It is not a new odd-weird exclusion record and does not
remove the stated primitivity or factor hypotheses.

Sources, provenance, complete certificates, generators, proof notes and audits:
SOURCE_COMMIT_URL.

The original proof and PR have not been rewritten. Independent review of the
classification and prior-art comparison is welcome.
