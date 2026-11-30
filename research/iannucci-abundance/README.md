# Iannucci's abundance bound for weird numbers

This directory contains a complete Lean proof of the upper bound conjectured in
Douglas E. Iannucci, *On primitive weird numbers of the form* $2^k p q$ (2015),
Section 3, equation (6).

For $k\ge1$, distinct odd primes $p<q$, and a weird number $n=2^k p q$, the theorem proves

$$
3\bigl(\sigma(n)-2n\bigr)<2^{k+1}\bigl(2^{k+1}+1\bigr).
$$

Equivalently, with $M=2^{k+1}-1$ and $E=\sigma(n)-2n$, it proves
$3E<(M+1)(M+2)$. The final statement uses Mathlib's `Nat.Weird`, ordinary
primality and oddness, and integer subtraction. Every bridge from divisors to
the arithmetic argument is included in the proof.

## Files

- [IannucciBound.lean](IannucciBound.lean): the complete proof in one file,
  importing only the pinned Mathlib.
- [Audit.lean](Audit.lean): axiom reports and an explicit statement guard using
  `Finset.sum` and integer subtraction.
- [proof.md](proof.md): a self-contained mathematical account, including the
  finite case analysis.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: reproducible dependency pins.

The main declaration is `WeirdAbundance.iannucci_weird_abundance`.
The general arithmetic lemma `WeirdAbundance.block_free_abundance_bound` does
not require prime parameters or a dyadic value of $M$.

## Reproduce the verification

Requirements: Lean's `elan`/`lake` tooling and the usual Mathlib build prerequisites.
In this directory, run:

```bash
lake exe cache get Mathlib.Data.Int.ModEq Mathlib.Algebra.Order.Ring.Int \
  Mathlib.Algebra.Ring.Divisibility.Basic Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases Mathlib.Tactic.Positivity \
  Mathlib.Algebra.Ring.Int.Parity Mathlib.NumberTheory.FactorisationProperties \
  Mathlib.NumberTheory.ArithmeticFunction.Misc Mathlib.Tactic.NormNum
lake build IannucciBound
lake env lean Audit.lean
```

If an existing project already uses the exact pinned Mathlib and Lean versions,
the single source file can also be copied there and compiled directly.

Verified versions:

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

The main theorem and arithmetic theorem report only:

```text
[propext, Classical.choice, Quot.sound]
```

There are no admitted proofs, extra axioms, or native evaluation shortcuts.
The complete source has also been compiled with both `autoImplicit` and
`relaxedAutoImplicit` disabled.

## Scope and provenance

The elementary divisor identities and binary-block setup are from Iannucci's
paper. The argument here confines a sequence of residues to a short interval,
derives a constant signed step, and excludes the resulting small steps by
symbolic inequalities and a kernel-checked finite analysis.

This result gives a proved restriction on searches relevant to Erdős 470. It
does not settle the existence of odd weird numbers or the infinitude of
primitive weird numbers. The exact abundance conjecture was not present in
the Left to Solve catalogue examined on 30 November 2026. The artifact is
submitted for independent statement, prior-art, and mathematical review; local
verification is distinct from acceptance by the project's official workflow.

The source calls the bound a conjecture. Searches undertaken during this work
did not locate a subsequent proof of the exact bound. We make no absolute
priority claim based on those searches.

Prepared for Maurizio Parton (`@parton69`) with ChatGPT (GPT-6 Astra Pro),
30 November 2026. The sigma helper identities also occur in the accepted
Left to Solve proof of `Erdos470.erdos_470.parts.ii.R2.H1` by `@ivillar`.
Code is released under the Apache License 2.0, consistently with the parent
repository and Mathlib.

## Reference

D. E. Iannucci, *On primitive weird numbers of the form* $2^k p q$, 2015,
Section 3, equation (6).
[arXiv:1504.02761](https://arxiv.org/abs/1504.02761).
Published version: *IOSR Journal of Mathematics* **11**(3), version III,
86-130; [doi:10.9790/5728-113386130](https://doi.org/10.9790/5728-113386130).
