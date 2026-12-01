# Final validation: combined two-hypothesis reduction

All targeted local checks completed on 1 December 2026. The exact merged
parent, canonical combined reduction, two arithmetic interfaces, rooted
statement guard and binding proof passed Lean. The unchanged official
static lint also passed. No upstream PR or platform acceptance is claimed.

## Canonical file and meaning

The sole current reduction candidate is
`Erdos470.erdos_470.parts.ii.R3.H2.R2.lean` in this directory, SHA-256
`311e4b28d99a41fa09bc7fa0cf25ab3c3e3154722b6a673cde7df4dc89ddfc26`.
It has **two hypotheses**, H1 for the common arithmetic obstruction and H2
for simultaneous prime values in either finite dyadic window. H1 is now
proved by the checked binding theorem. H2 remains open.

The above-only wrapper under `../variable_c/` and the three-H wrapper under
`drafts/` are superseded. Their mathematical notes remain useful, but they
are not alternative current submissions. Older publication instructions
in frozen research notes predate the newly verified batch protocol; follow
`HANDOFF.md` and the main `platform/platform-limits.md` instead.

## Environment and immutable inputs

- Lean 4.33.1.
- formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Strict options `-DautoImplicit=false -DrelaxedAutoImplicit=false` throughout.
- Arithmetic interface/audit used `-j1 -M4500`.
- Parent, wrapper and binding used `-j8 -M4500` because legacy imports take
  approximately 100 seconds in this environment.

The current source bytes and their isolated build copies were both compared
to the input hashes recorded before each compiler invocation. Every hash
matches. No source was changed during its compilation. The original parent
R3 was copied byte-for-byte, with no diagnostic annotations or module-header
changes. No altered ancestor cache was used.

`gate-inputs.json` records the repository head and source hashes for the
parent, official lint, full checker and catalogue. `build-report.json`
records the actual commands and results. Machine-readable final status is
in `validation-summary.json`.

## Targeted build results

| Module | Exit | Seconds | SHA-256 |
|---|---:|---:|---|
| `BelowCubeArithmetic` | 0 | 10.318 | `8837d2ec8a3598c1b3e04d1a288cf0eb6c7a0b5f8a210cf6864150a79e5103ae` |
| `CombinedAudit` | 0 | 1.723 | `874cb50b4ad87834a4de34d785145b018e775a6bbda1f6dfd8d17afe1c4d1077` |
| `OMAReductions.R_Erdos470_erdos_470_parts_ii_R3` | 0 | 101.284 | `faa0d8b509f590f294ee97e077774e4f1901097e0ac57b05ff6249eb8648a629` |
| `OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2` | 0 | 112.118 | `311e4b28d99a41fa09bc7fa0cf25ab3c3e3154722b6a673cde7df4dc89ddfc26` |
| `CombinedBindings` | 0 | 96.471 | `2ce0e2896a8553782c336aa0117c02703ab6664b5c9e05e3751fe5036d2f3954` |

The above-family interface and its five original dependencies were already
checked in `../variable_c/`; the below-family core was checked in
`../below_cube/`. Their own validation reports retain those input hashes.

## Natural subtraction and binding to the target

`BelowCubeArithmetic.arithmetic_nat` proves the exact natural-number
interface for the below family. Its window implies c<=x, and the proof
establishes that inequality before casting x−c to an integer difference.
Similarly it establishes abundance before casting the excess S−T. These
steps prevent a mistaken identification of truncated natural subtraction
with integer subtraction.

`CombinedBindings.solved_H1` performs a case split on the final H1's
family disjunction and applies the two verified interfaces. This is a proof
of the actual imported final H1, not a copied look-alike proposition.

The same file checks the reduction theorem against the fully rooted type:

    _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1 →
    _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H2 →
    _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3.H2

This guard passed. It matches the target-guard principle used by the official
checker and rules out accidental namespace shadowing in this binding.

## Axioms

`CombinedAudit.build.log` reports only propext, Classical.choice and
Quot.sound for each arithmetic interface. `CombinedBindings.build.log`
reports:

- final reduction `main`: propext, Quot.sound;
- final `solved_H1`: propext, Classical.choice, Quot.sound.

No sorryAx or additional project axiom appears. The binding log includes
non-fatal module-docstring style warnings; these are not compiler errors
and do not alter the kernel result.

## Official gate boundary

The unchanged official static lint returned exit0, ok=true, no errors,
and H1/H2 character lengths 365/267. `official-lint.json` is its complete
output. It ran in an isolated staging directory with exact parent and
candidate bytes, against the saved catalogue.

The full unchanged `tools/check.sh` has **not** been run for this new
combined candidate. Manual strict compilation, the rooted guard, and the
axiom audit are not an `accepted` verdict from that script or from the
platform. Codex must run the applicable unchanged official/batch gate on
fresh current-main dependencies before any upstream submission, preserving
the exact source bytes and verdicts. The separate monofile H1 under
`../combined-child/` also needs its own exact-file verification report;
this report certifies its modular mathematical binding, not that future
standalone file by implication.

The independent mathematical audit in
`../variable_c/independent-audit.md` covers the separate above and below
families. The reviewer did not repeat an independent audit of this final
combined wrapper. The present compiler and binding checks nevertheless
apply to the exact final wrapper bytes stated above.

## Publication state

No publication was performed by this research agent. The verified current
protocol supports parent reduction plus H1 proof in the same `[batch] ` PR,
using reductions-before-proofs staging. Publication remains suspended while
the shared account/global quota block persists. See `HANDOFF.md` and the
main platform report for the verified limits, batch semantics, partial-merge
handling and the one-time refresh required in the next authorized execution.

The source mathematics is separated from open questions and computation:
no infinitude theorem, odd-weird exclusion beyond the separate existing
work, absolute novelty claim, or numerical size record follows from this
reduction. H2 is a precise remaining prime-distribution problem.
