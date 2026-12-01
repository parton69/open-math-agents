# Proof child for the combined two-family reduction

## Candidate and exact target

The submission candidate is
`proofs/Erdos470.erdos_470.parts.ii.R3.H2.R2.H1.lean`.
It proves exactly
`OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1`, with the disjunction of the
above-cube and below-cube families. The two branches use their separately
verified natural-number arithmetic interfaces. No primality or infinitude is
proved here; the combined parent's H2 remains open.

The exact two-hypothesis parent is the adjacent
`../combined-reduction/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean`, SHA-256
`311e4b28d99a41fa09bc7fa0cf25ab3c3e3154722b6a673cde7df4dc89ddfc26`.
Do not substitute the superseded three-hypothesis parent or the earlier
single-family proposal having the same filename.

## Deterministic assembly

Run `python assemble.py` from this directory, or invoke that script by its path.
It accepts `--baseline /absolute/path/to/weird470-refinements/lean`.
Without that flag it tries the original integration layout, then the sibling
published archive `research/weird470-integration-2026-11-30/`. The logical
source labels in the generated comments and manifest stay unchanged, so both
layouts produce the exact same candidate bytes.
The script pins every input by SHA-256, then copies 24 actual dependency
declarations verbatim from seven source modules. It preserves their namespaces
and explicitly restores the required `open` commands. Global options are not
copied: only permitted per-declaration numeric `maxHeartbeats` and `maxRecDepth`
options are introduced.

Only `BlockFree` from IannucciBound, the two residue-construction lemmas, the
dyadic core, the two admissibility certificates and their natural-number
interfaces are required. GeneralAbundance, primality certificates, theorems
about primitive weird numbers, and numerical examples are not dependencies
of this arithmetic child. The complete extraction map and hashes are in
`assembly-manifest.json`.

The candidate has exactly two imports: the exact parent module first, then
`Mathlib`. It contains no debugging commands or additional custom imports.

## Verification records

Recorded on 1 December 2026:

| Check | Result |
|---|---|
| Candidate | 20,067 bytes; SHA-256 `27f09aa4bc5d7bb8b4afe895633d3bf5d4a34b973055a7daf3718518e5e2adde` |
| Unchanged official static lint (snapshot `ad2a4553f528e01e56f6905469ea2c8a969292b3`) | PASS, exit 0 |
| Monofile compile against the exact compiled parent | PASS, exit 0 in 130.72 seconds |
| Exact-root H1 target guard | PASS |
| `OMA.solution` axiom audit | `propext`, `Classical.choice`, `Quot.sound` only |
| Complete official platform gate | Not run |

The single development-compile warning reports an unused `hh` binder in the
verbatim residue certificate. There are no Lean errors, and no warning-suppression
option or source alteration was introduced.

`python run_validation.py --lint-only` reconstructs the candidate and runs an
unchanged copy of the official static linter in `lint-staging`. The exact
unmerged parent and its catalogue ancestor are placed there only for this
isolated check; no canonical accepted source is changed.

`python run_validation.py --timeout 300` also performs a bounded development
compile against the exact real parent `.olean` already built in the adjacent
combined-reduction directory. The checked file is byte-for-byte the candidate
followed by an exact-root target guard and an axiom audit. It uses no arithmetic
module `.olean` search directories, so all arithmetic proof dependencies must
come from the monofile itself. Source options `autoImplicit` and
`relaxedAutoImplicit` are both false, with `-j8 -M6500`.

Read `validation-report.json` and `real-parent-build.log` for the recorded
status, commands, actual parent `.olean` hash, source hash, timing and audit.
The static linter result is separately in `official-lint.json`.

This procedure is a real-parent kernel development check, **not acceptance by
the complete platform `tools/check.sh` gate**. That official resource and staging
gate remains a Codex publication prerequisite even when the development check
passes. Refresh the platform protocol, pins, available tree slot and quotas
before submission. Under the new batch protocol the parent reduction and this
proof can be included together if the reduction phase accepts the parent;
for separate PRs the parent must first be merged.

Original research sources, accepted ancestor sources, genuine Lake traces and
canonical build caches are left unchanged by both scripts. The build directory
contains development artifacts only and must not be promoted into an accepted
prerequisite cache.

The original validation runner records the original integration environment.
On another machine, adapt its Lean/project paths or use the package's portable
`tools/reproduce_research.py`; final publication still requires the current
official checker. The assembler itself needs no Lean installation.
