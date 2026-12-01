# Compact Lean proof of the valuation-17 classification

## Status and scope

This package contains a one-file candidate for the pending Left to Solve child
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H2`.
It classifies the specified odd primitive-abundant slice below `10^21`:
three-adic valuation at least 17, at least six distinct prime factors, and a
repeated largest prime. Exactly two integers survive:

- `588559703517797997645`;
- `746118080608592159775`.

The associated parent reduction supplies explicit subset-sum witnesses for
these two values. The finite classification is not a new global lower bound
for odd weird numbers.

The candidate in `candidate/` is **507400 bytes**, within the **524288-byte**
platform cap. Its SHA256 is
`62a02a48b75d35caaf33102ca8d6c078ebcb78a858d39e908b1de24ccba00438`.
The unmodified static platform linter accepts it.

**Complete development kernel verification has succeeded. Official platform
acceptance has not yet been obtained.** The frozen development harness checks
all 414 intermediate certificates, all six roots, the classification bridge,
and the exact `OMA.solution` type. Its two final axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

The production candidate uses the required real parent import. The development
harness instead imports already checked Core modules and copies the pending
parent's exact H2 expression. The shared proof sections are byte-identical;
the H2 expressions match after whitespace normalization. A separate kernel
check verifies the shortened generic Core and A17 checker used in the one-file
assembly. The full production file must still pass the official gate with its
real import graph, and its parent must be merged before this child can be
submitted. Import overhead can change memory use and runtime.

## Recorded verification

`validation/FullNarrowCost15k.lean` was checked with Lean 4.33.1 using normal
compiler settings and `--memory=6500 --threads=1 --profile`. The run returned
exit code 0 on 1 December 2026:

| Measurement | Result |
|---|---:|
| Wall time | 1264.348263727 seconds (21.07 minutes) |
| User CPU | 1230.221595 seconds |
| System CPU | 28.576356 seconds |
| Peak RSS | 6388492 KB |
| New axioms | None |
| Final axiom reports | `propext`, `Classical.choice`, `Quot.sound` |

The log, resource measurements, static-lint result, and complete validation
manifest are in `validation/`. The preserved `COMPACT_VALIDATION.json` records
the paths and commands from the original workspace; those paths are historical
measurement metadata. `PUBLICATION_MANIFEST.json` gives the portable bundle
paths and file hashes. No old failed candidate or speculative performance
experiment is included in this package.

The measured development run is below 30 minutes. This does **not** establish
official resource acceptance for the real parent import. The peak memory is
materially close to the development cap and must be checked under the actual
platform environment.

## Baseline and provenance

The baseline is the previously published **442-file** research package at:

`parton69/open-math-agents`, commit
`1b336a16f104e26ce73e92331e618413c7c11a27`, directory
`research/weird470-refinements`.

Repository URL:
https://github.com/parton69/open-math-agents/tree/1b336a16f104e26ce73e92331e618413c7c11a27/research/weird470-refinements

`baseline_inputs.json` pins the SHA256 hashes of the 193 original certificate
files and the two Core files used here. The original source notices and
mathematical provenance are retained. The generic Core component includes an
inherited introduction describing its earlier exponent-18 application; only
the general helpers are retained from that module in this candidate.

The Lean project used for verification had these pins:

| Component | Pin |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

## Reproduce the source without Lean

The standalone assembler has no dependency on an earlier experimental candidate.
From this directory, run:

```bash
python assemble.py
```

It reconstructs the complete source from `components/` and verifies both the
507400-byte size and the exact SHA256. `python assemble.py --write` intentionally
rewrites the same frozen candidate.

To regenerate the numeric certificate data from the baseline as well, run:

```bash
python pack_certificate.py /absolute/path/to/research/weird470-refinements
python assemble.py
```

The packer first checks all pinned baseline input hashes. It expands the original
solved-state references, verifies each state transition, splits the trees by an
estimated decoder-work bound of 15000, and independently decodes every numeric
stream back to its exact tree. It then verifies the regenerated packed-source
hash. The report is `packed_data_audit.json`.

There are 341651 expanded nodes, 414 intermediate chunks, and six roots. The
1533 original solved-state references each occurred once; this compression does
not rely on an alleged repeated proof DAG.

## Reproduce the development Lean check

Use the pinned formal-conjectures/Mathlib project with its ordinary dependencies
available. Prepare an independent directory for the two baseline Core modules
and their `.olean` files, then use that directory in `LEAN_PATH`. For example,
from the pinned Lake project:

```bash
BASELINE=/absolute/path/to/research/weird470-refinements
PACKAGE=/absolute/path/to/this/package
REPRO_LIB=/absolute/path/to/a/new/repro-lib
mkdir -p "$REPRO_LIB/OddHighExponent" "$REPRO_LIB/OddValuation17"
cp "$BASELINE/lean/OddHighExponent/Core.lean" "$REPRO_LIB/OddHighExponent/Core.lean"
cp "$BASELINE/lean/OddValuation17/Core.lean" "$REPRO_LIB/OddValuation17/Core.lean"
export LEAN_PATH="$REPRO_LIB${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --memory=3000 --threads=1 -o "$REPRO_LIB/OddHighExponent/Core.olean" "$REPRO_LIB/OddHighExponent/Core.lean"
lake env lean --memory=3000 --threads=1 -o "$REPRO_LIB/OddValuation17/Core.olean" "$REPRO_LIB/OddValuation17/Core.lean"
lake env lean --memory=6500 --threads=1 --profile "$PACKAGE/validation/FullNarrowCost15k.lean"
```

The original generic-Core extraction check is also provided as
`validation/GenericCoreCheck.lean` with its log. It can be checked directly in
the same pinned Lake project. Neither development file is a substitute for the
production candidate's prescribed platform import.

## Trust boundary and mathematical bridge

The numeric decoder builds the existing `OddValuation17.Certificate` datatype.
Every generated check uses the unchanged `checkCertificate_sound` theorem with
`by decide +kernel`. An incorrect numeric stream or external packer cannot
establish a false closed state: the decoded tree must pass the original sound
checker in the Lean kernel. `CheckedState` is an ordinary proof-carrying record;
its noncomputable definitions introduce no axiom or unsafe operation. No
native decision tactic, altered checker, or trust-setting override is used.

The classification bridge uses the three possible cofactors. The smallest
surviving cofactor already satisfies
`3^18 * 4557526410415 = 1765679110553393992935 > 10^21`, forcing valuation 17.
The third cofactor yields a deficient integer. Consequently the larger
exponent-18 certificate is unnecessary for this exact H2 target.
