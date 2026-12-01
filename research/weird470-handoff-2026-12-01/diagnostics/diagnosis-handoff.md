# Lean restoration and the first odd ancestor: handoff

Status frozen on 2026-12-01 after the final controlled A/B experiment. No Lean process owned by this subtask remains active. The compiler slot was returned to `variable_c_research`.

**The official gate for the proposed odd reduction is still pending.** This report does not replace the earlier prerequisite-build fault with an acceptance. A direct, kernel-checked candidate for a two-line performance correction has been prepared, but it has not been applied to any canonical source or published.

## Restored environment

The isolated working root is `/workspace/scratch/4163180ef221/integration470/lean-validation`.

- Lean: `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Toolchain binary directory: `toolchain/lean-4.33.1-linux/bin` under this root.
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, in `formal-conjectures/`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Checker snapshot: open-math-agents `ad2a4553f528e01e56f6905469ea2c8a969292b3`, in `open-math-agents/`.
- All nine dependencies were fetched at the exact hashes in the pinned manifest. See `dependency-fetch.json` and `fetch_dependencies.py`.
- `lake exe cache get` completed successfully for all 8,690 files through the official Mathlib cache. See `cache-get.log`.
- `lake build 'FormalConjectures.ErdosProblems.«470»'` completed successfully: 274.93 seconds, peak RSS 3,330,364 KB. Its source and genuine Lake outputs were retained.

The official Lean tarball was downloaded from `https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst`. Its 570,405,234 bytes matched the SHA-256 digest published by GitHub: `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. See `toolchain/release-verification.json`.

No network denial was bypassed, no credentials were accessed, and no existing user checkout was used. The checker checkout is sparse to save disk space; the reductions, statements, data, and tools required by the checker are present. The FC library declarations added to its local lakefile use the same options as the unmodified checker. No `.trace` file was forged, no timestamps were changed, and no diagnostic object was copied into the genuine build cache.

## What blocks the odd path

The unchanged first ancestor is:

`reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.lean`

Its SHA-256 is `26c95b57c3f7aee1d2782df3bd881cf6f5adbf306f2072334240ab3dfe6295ea`.

The source is still byte-for-byte identical in the upstream checkout, the staged `OMAReductions` directory, and `first-odd-ancestor.lean`. A genuine Lake build was stopped after roughly three minutes with no completed ancestor object. A direct run of the original source at `-j1` subsequently reached the 360-second observation limit; the import alone took 144 seconds. Neither run produced a proof acceptance.

A diagnostic modern-module copy, with the same mathematical declarations, completed in 26.28 seconds. This copy is **not a submission** and must not be used to seed an official cache. It only showed that the mathematics itself can elaborate quickly with the modern import path.

The decisive experiment compared two legacy files at the same `-j8` and `-M6500` settings. Both append the same `#print axioms` command, and neither contains the earlier IO markers. The only mathematical-source edits in the second file are the two explicit Nat binder annotations described below.

| Direct legacy experiment | Outcome | Wall time | Import time | Peak RSS |
|---|---|---:|---:|---:|
| Original source plus axiom audit | Observation timeout, exit 124 | 240.94 s | 102 s | 4,889,012 KB |
| Two explicit Nat binder annotations, same audit | Kernel run passed, exit 0 | 111.18 s | 108 s | 4,949,752 KB |

The corrected variant completed the mathematical declarations almost immediately after import. Its final axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.

This supports the two-line annotation as a concrete elaboration-performance correction in this environment. It does not prove that the unannotated file can never complete, or that every host has the same timing. The original source may work within the official budget on a different host. The comparison also separates the slow legacy import from the additional delay in elaborating the unannotated declarations.

## Minimal candidate correction

In **both H1 and H2**, replace:

```lean
∀ n < 10 ^ 21, Odd n → n.Abundant → ...
```

with:

```lean
∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant → ...
```

The bounded quantifier already ranges over natural numbers; the annotation makes the inferred type explicit. No assumption, conclusion, proof body, namespace, import, or numerical bound is changed.

The clean candidate, with no debugging commands, is:

`proposed-fix/reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.lean`

It has **3,195 bytes**, SHA-256 `e257139e00dca154dc4c8a56fb02ff4e49994dcea45556b3374012dc7f16aad3`.

The exact diff is `proposed-fix/annotate-nat-binders.patch`, SHA-256 `0f186f65046b632db20e20e8164a048e2e40ecabe0b4eab1d25f8c1544f5f801`.

The successful diagnostic input is exactly this clean candidate followed by the single axiom-audit command; that prefix relationship has been checked byte for byte. This candidate is separate from all canonical sources. It has not been submitted to the platform checker. If a repair PR is appropriate under the current platform rules and pending-PR limits, preserve the original reduction author's credit and explain that this is a performance correction with unchanged mathematical statements.

## Reproduction

Run from the parent directory of `lean-validation`, or adapt the paths if the archive has been relocated. `run_direct.py` reads the dependency path list from `lean-path.txt`, uses the restored official compiler, records process-level CPU/RSS and timeout status, and terminates its child process group at the observation limit.

```bash
python lean-validation/run_direct.py diagnostic-untyped-legacy 240 UntypedLegacyFirst.lean -Dprofiler=true -Dprofiler.threshold=20 -j8 -M6500
python lean-validation/run_direct.py diagnostic-typed-legacy 300 TypedLegacyFirst.lean -Dprofiler=true -Dprofiler.threshold=20 -j8 -M6500
```

The runner sets `LEAN_NUM_THREADS=1` in its environment, while the Lean command explicitly requests `-j8`; the recorded untyped run had nine live threads after import. Both A/B runs used the same environment and flags. The differing outer timeout limits do not affect the comparison: the corrected file completed at 111.18 seconds, well before either limit.

For a relocated environment, regenerate `lean-path.txt` using the pinned FC checkout's `lake env printenv LEAN_PATH`; the archived absolute paths are not portable. The two diagnostic source files are under `diagnostics/`.

Use these records for the controlled experiment:

- `diagnostic-typed-legacy.log` and `.status.json`;
- `diagnostic-untyped-legacy.log` and `.status.json`;
- `RESTORE_VALIDATION_STATUS.json`, containing source hashes and all job records.

The earlier `LegacyFirstMarked.lean` run contains IO markers and is exploratory evidence only; it is not the controlled comparison. Resource figures from the earlier timed-out Lake wrapper may omit killed descendants, so the table above uses only the later direct-compiler measurements.

## Next steps for Codex

1. Refresh upstream state and the platform protocol, including the newly reported pending-PR limits. Compare the relevant ancestor bytes and dependency pins before relying on this snapshot.
2. Keep the existing canonical reduction unchanged while deciding whether the unannotated source builds adequately on the new host. Genuine ordinary Lake precompilation outside the checker's preparation window is permitted; fabricated traces or diagnostic-cache substitutions are not.
3. If the annotation repair is needed, run the clean two-line candidate through the current unmodified checker in a separate branch, preserving attribution. Follow the platform's rules for modifying an already merged reduction and await the required merge before treating it as the current imported prerequisite.
4. Build the unchanged ancestor chain genuinely with Lake, then run the official checker on the exact odd candidate. Do not label its earlier exact-parent development harness as official acceptance.
5. The proposed odd reduction source remains 9,627 bytes, SHA-256 `0a9714499dd391fe2776ff3de5f7fc34de692337cdad3f35a25f7f02b6c1d70c`, at the separate publication path. Its current static lint passes, recorded in `odd-current-lint.json`.
6. For separate PRs, submit the compact H2 child after its exact parent reduction is merged. The batch protocol independently checked at platform commit `8e9001cc…` permits a parent reduction and its proof child in one `[batch]` PR: the reduction phase precedes the proofs phase, and credit is deferred for 48 hours. In either route the exact actual-parent import and resource gate must pass. The compact child's earlier development-harness result is not that gate. Recheck the current protocol before submission; this operational note does not change any diagnostic result.

No further ancestor-diagnostic experiments or canonical-source modifications were made after the final A/B run. All canonical ancestor sources and genuine build caches have been left intact for the handoff.
