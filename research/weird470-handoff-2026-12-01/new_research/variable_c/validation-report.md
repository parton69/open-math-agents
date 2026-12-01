# Validation report: variable dyadic family

Checked 1 December 2026 in an isolated build directory. This report supersedes
the development-status sentences in the earlier frozen research note. It
records local kernel checking, not platform acceptance or publication.

## Catalogue-wrapper status update

The above-only catalogue candidate retained in this directory is now historical.
The canonical candidate is in `../combined-reduction/` and combines the above
and below families in one arithmetic H1, with one prime-distribution H2. Its
own build, binding audit, and official-check status are recorded there.
This does not change any of the verified mathematical source hashes below.

## Pinned environment

- Lean 4.33.1.
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Strict flags: `-j1 -M4500 -DautoImplicit=false -DrelaxedAutoImplicit=false`.
- The original `IannucciBound`, `GeneralAbundance`, `Construction`,
  `DyadicFamily`, and `DyadicGeneral` sources were recompiled successfully
  before the new modules. Builds used copies under `build/`, not changes to
  another agent's clone or to the original research archive.

## Successful final builds

| Source | Exit | Seconds | SHA-256 |
|---|---:|---:|---|
| `VariableCArithmetic.lean` | 0 | 3.481 | `e27f69629db8c340dc1d749e9cac0eb0e6899112817919f308fcb5e06200118c` |
| `VariableCPrimes.lean` | 0 | 4.984 | `91c68b25ebaf420c3d3778097b077da011a4870da4f8e64c2332942d8e26721d` |
| `VariableCPolynomials.lean` | 0 | 6.444 | `07f23f4d71bd888d40aa55a653c4fe61aac0fc571f5b8d58a81ad1d79802d3ec` |
| `AuditVariableC.lean` | 0 | 1.943 | `e97c00a5ca64613fbdcbb2e0154499b6da65a41e5b3742e348c1bf22cc07d6c1` |

The hashes were compared after the successful builds against both the
canonical sources and their exact isolated build copies; all match. The
full commands and results are in `validation-summary.json`. The experimental
`build-report.json` also retains failed development attempts; those failures
are superseded by the successful rows above. An early runner computed a
source hash after a failed compile, while a correction was being edited;
that failed row's source hash is not an immutable build snapshot. The final
successful hashes were independently compared to both copies, and the runner
now hashes its copied input before launching Lean.

## What the kernel has checked

`VariableCArithmetic.arithmetic_nat` proves the exact natural-number H1
statement of the proposed R3.H2.R2 reduction. It handles the natural
subtractions explicitly: positivity is established before subtraction is
cast to the integers. There is no implicit assumption that truncated natural
subtraction equals integer subtraction.

`VariableCPrimes` proves the two prime factors
`4722366764341975018609` and `79228908648168414443901911531` using full recursive
Lucas certificates. It then proves primitive weirdness at m=24,c=157 and
the exact excess `1022645456294093390771256056134800616`. No external
probable-prime result enters those Lean proofs. The independent
`verify_lucas.py` check also passed for all 28 certificate nodes using only
Python standard-library exact integers.

`VariableCPolynomials` proves the following statements over the integer
polynomial ring and residue fields:

- The two values are coprime for every integer x,c.
- The two polynomials are comaximal in Z[c] for every integer x.
- The cubic P_x is irreducible in Z[c] for every integer x>0.
- The quartic Q_x is irreducible in Z[c] for every even integer x.
- For every integer x and every prime ell, some integer c makes
  P_x(c)Q_x(c) nonzero modulo ell. This proves absence of a fixed prime
  divisor, including the small primes 2,3,5,7 and all larger primes.

For monic integer polynomials, irreducibility over Q follows mathematically
by Gauss's lemma. The exposed Lean declarations are stated over Z[c]; no
separate rational-polynomial corollary has been claimed as compiled. The
stronger quartic result for every x>=0 has a checked paper argument in
`strengthened-paper-results.md`; its odd-x cases are not covered by the
current Lean theorem.

## Axiom audit

`AuditVariableC.lean` printed axioms for ten central declarations, including
all results just listed. Its complete output is `AuditVariableC.build.log`.
The union is exactly:

    propext, Classical.choice, Quot.sound

There is no `sorryAx`, additional project axiom, or `native_decide` trust
step. The finite residue-field decisions use kernel-reduced `decide`.

## Remaining platform and research boundaries

The exact catalogue file
`Erdos470.erdos_470.parts.ii.R3.H2.R2.lean` still requires its own compile
against the current parent and the unchanged official platform checker.
Successful checking of H1 does not by itself certify that wrapper's import,
name, target, or platform structure. A fresh collision search and the
platform publication protocol are still required before submission.

The H2 condition about simultaneous prime values in a moving finite window
remains an open question. The finite scan has 641 prime or probable-prime
pairs among 2,541,331 tested odd c values for 5<=m<=60, on 35 scales. Its
uncertified large entries remain explicitly probable primes; neither this
scan nor local admissibility proves infinitude. The m=24,c=157 example is
separately certified and is not asserted to be a new size record or first
discovery of that integer.

## Reproduction

Run `run_builds.py` with the supplied defaults inside the integration layout,
or supply `--formal-conjectures`, `--lean-bin`, `--baseline`, and
`--build-dir`. The selected environment must contain the pinned dependencies.
The runner builds the five original dependencies, then the three new modules
and the axiom audit, serially. To repeat only the new checks after their
dependencies are present:

    python run_builds.py --only VariableCArithmetic VariableCPrimes VariableCPolynomials AuditVariableC
    python verify_lucas.py

Do not archive `build/` or `__pycache__/` as source deliverables. Preserve the
Lean/Python sources, certificate JSON, research notes, scan data, validation
summary, and final build logs.
