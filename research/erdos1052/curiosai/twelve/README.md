# Twelve odd prime divisors in Erdős Problem 1052

All 9,621 dependencies of the final audit targets passed an independent compilation from the public sources. The explicit divisor-sum formulation and the classification through twelve odd primes passed separate endpoint checks. [Verification report](verification.md)

No positive unitary perfect integer has exactly twelve distinct odd prime divisors. Since every unitary perfect integer is even, this also excludes exactly thirteen distinct prime divisors in total. Erdős problem 1052 asks whether there are finitely many unitary perfect numbers over all support sizes.

Together with the earlier classification through eleven odd prime divisors, this proves that the five known unitary perfect integers are the only ones with at most twelve distinct odd prime divisors. Any sixth example must have **at least thirteen distinct odd prime divisors**. Both corollaries have been checked in Lean. [Combined Lean proof](AtMostTwelve.lean) · [Earlier classification and archive](../through-eleven/README.md)

The proof begins with the official predicate `Erdos1052.IsUnitaryPerfect`. Each candidate is brought to one of 1,341 prefix rows. The last reduction leaves 1,412 pairs of a row and an exponent of two. Lean checks that every pair is impossible and then applies the coverage theorem to the original integer. Its axiom report contains exactly `propext`, `Classical.choice`, and `Quot.sound`. An independent reader of the Lean declarations matched every frozen bit across the 28 terminal ranges. [Lean theorem](TwelveTerminalR78f222c054ec.lean) · [Mathematical proof](proof-outline.md) · [Statement audit](statement-audit.md)

The complete source archive contains 9,873 Lean source modules, including the ancestor reductions. Its SHA-256 digest is `9fc2d6dd8a8000850f44f9d1494b8a8f829a25696b466b3f18943ec24a0efb48`. It includes the final theorem, the separate thirteen-total-prime formulation, the kernel axiom reports and the coverage auditor. [Part 1](twelve-odd-78f222c054ec-complete.tar.xz.part-01) · [Part 2](twelve-odd-78f222c054ec-complete.tar.xz.part-02) · [Part 3](twelve-odd-78f222c054ec-complete.tar.xz.part-03) · [Checksum](twelve-odd-78f222c054ec-complete.tar.xz.sha256)

To replay the theorem, download the archive and its checksum. Use an initialized Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and the pinned Mathlib packages.

```sh
cat twelve-odd-78f222c054ec-complete.tar.xz.part-* > twelve-odd-78f222c054ec-complete.tar.xz
sha256sum -c twelve-odd-78f222c054ec-complete.tar.xz.sha256
tar -xJf twelve-odd-78f222c054ec-complete.tar.xz
cd twelve-odd-78f222c054ec-complete
sha256sum -c SHA256SUMS
python3 audit_terminal.py --negative-controls
python3 replay_lean.py /path/to/formal-conjectures --module TwelveTerminalR78f222c054ec --workers 2 --memory 22000 --build ./fresh-build
```

For the combined corollaries, also replay the [eleven-prime archive](../through-eleven/README.md). The 227 source modules shared by the two archives agree byte for byte. From the initialized Formal Conjectures checkout, pass absolute paths to the two object directories and to the downloaded combined proof.

```sh
lake env bash -c 'export LEAN_PATH="$1:$2:$LEAN_PATH"; exec lean -j 1 -M 22000 "$3"' _ /path/to/twelve-build /path/to/eleven-build /path/to/AtMostTwelve.lean
```

CurioSAI Lab, Maurizio Parton (`parton69`), Codex, primary model `gpt-6.2-astra`. The three upstream ancestor reductions credit `@adammcarter`. This complete proof was obtained after the November event deadline and is published on the research fork.

## Earlier reduction snapshots

The certified Lean reduction applies to a unitary perfect integer with exactly twelve distinct odd prime divisors. It gives a six-component prefix, the exact exponent of 2, and six remaining odd components. The snapshot has **2230 retained prefix–exponent pairs**, spread over 201 rows and 97 exponents. The Lean component interval proof covers all 1,341 prefix rows and rules out 20267 of the 22,497 pairs admitted by the previous reduction. The remaining pairs still require ordinary-kernel exclusion for a fully formal classification.

The endpoint is `OMA.ComponentSearch.RefinedR7fa674525268.twelve_refined_cases` in `src/TwelveRefinedR7fa674525268.lean`. Its axiom report contains `propext`, `Classical.choice`, and `Quot.sound`. The archive contains all 7749 local Lean source dependencies, including the public ancestor reductions.

The mask audit matches every literal Lean prefix with its numerical input. The row already containing the base 2 is excluded by the distinct-base condition on the after-even suffix.

`src/TwelveSupportR7fa674525268.lean` verifies an explicit necessary divisor and a list of prime factors with exponent one for each surviving dyadic exponent. The numerical table is `numerical/TwelveSupportR7fa674525268.json`. Run `python3 audit_support.py` from the extracted directory to check the table.

`src/TwelveSupportFactsR7fa674525268.lean` verifies the simple-prime thresholds and upper bounds on the six smallest odd prime divisors.

`src/TwelveSquarefreeRf68b959b89b8.lean` gives a separate smaller mask for the squarefree odd part. Run `python3 audit_squarefree.py` from the extracted directory to check its table.

S. W. Graham proved in 1989 that the unitary perfect integers with squarefree odd part are exactly 6, 60 and 87360. The finite certificate independently checks the fixed-support case in Lean and lets the remaining search focus on nonsquarefree odd parts. [Graham, *Unitary Perfect Numbers with Squarefree Odd Part*](https://www.fq.math.ca/Scanned/27-5/graham.pdf)

`src/TwelveSquarefreeClosedRf68b959b89b8.lean` proves that a unitary perfect integer with twelve distinct odd prime divisors cannot have squarefree odd part. The final source checks every pair in the squarefree mask with an exact suffix verifier.

`src/TwelveNonsquarefreeR7fa674525268.lean` combines the residual case reduction with the proof that every potential case has nonsquarefree odd part.

`src/TwelveRepeatedPrimeR7fa674525268.lean` shows that some odd prime at least eleven appears with exponent at least two in any potential case.


## Archived numerical results

The original fixed-even traversal exhausted its finite grid with zero recorded solutions and zero unfinished pairs. It chose the dyadic component before searching the odd suffix. The following report audits all eight checkpoint sets against the original grid.

```text
pass 1: 1341 prefixes, 1964108 cells, 1250 explicit open cells
pass 2: 1250 checked cells, 760 open across all passes
pass 3: 760 checked cells, 659 open across all passes
pass 4: 659 checked cells, 165 open across all passes
pass 5: 141 checked cells, 102 open across all passes
pass 6: 6 checked cells, 98 open across all passes
pass 7: 98 checked cells, 12 open across all passes
pass 8: 12 checked cells, 0 open across all passes
all staged checkpoints accounted for, 372682550 recorded search nodes, no solutions
```

The independent traversal keeps the power of 2 in the sorted component order. It found no solutions and retains an explicit unresolved frontier. Resource-limited intervals and successful retries are tracked separately in its checkpoints.

```text
Ordered initial traversal reached 1341 roots with 56 open and 495426139 recorded nodes.
Interval retry reached 538 of 538 intervals, leaving 0 missing and 37044 unresolved children after the later rechecks. No solutions were recorded.
```

A further fixed-even recheck uses the earlier, larger `TwelveRefinedR5605c9bdade7` mask. Every current retained pair belongs to that mask. This recheck restricts large named mandatory primes to the checked index and keeps other denominator factors as anonymous blocks.

```text
6654 expected, 6654 evaluated, 0 missing, 0 unresolved, 252484165 recorded nodes, no solutions
```

## Arithmetic used in the traversals

An ordered prefix has a reduced residual ratio $P/Q$. A suffix with components $x_1,\ldots,x_k$ must satisfy $Q\prod_j(x_j+1)=P\prod_j x_j$. Assigning a component $x$ replaces the ratio by the reduced form of $Px/(Q(x+1))$. Coprimality forces each prime-power part of the denominator into a component with that prime base. Every base occurs in at most one component.

The fixed-even traversal combines the denominator constraint with bounds from the two-adic valuation of the successors. It bounds the smallest component by the residual ratio and uses products of forced lower bounds to tighten this interval. When the ordering leaves a wide interval and a prime is compulsory, the traversal assigns that prime's component first over a bounded power list. The other components keep their previous lower bound. When only two components remain, the identity $((P-Q)x-Q)((P-Q)y-Q)=PQ$ permits exact division tests. Open records preserve any range that reached a resource limit.

The last fixed-even retry also bounds a remaining component using an assigned odd prime $p$ that divides $P$. The balance and coprimality give $p\mid x_j+1$ for some remaining $x_j$. Since the even component has already been assigned, each such successor is even. Thus $x_j\ge 2p-1$, which tightens the upper bound on the remaining abundancy.

The independent traversal starts with increasing components and counts the power of 2 among the unassigned components until that power occurs in order. Its separate endpoint calculation uses the same balance identity. A later recovery pass may assign a compulsory component out of order when a sorted interval is wide. The supplied Wall positive control recovers the known integer $146361946186458562560000$.

## Verify the files and audits

Run from the extracted directory.

```sh
sha256sum -c SHA256SUMS
python3 audit_mask.py
python3 numerical/audit_staged.py
python3 numerical/audit_ordered.py
python3 numerical/audit_fixed_certified.py TwelveRefinedR5605c9bdade7
```

The last command returns status 1 when the archived recheck has unresolved cells. It lists those cells.

## Replay the Lean certificate

Use an initialized Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with toolchain `leanprover/lean4:v4.33.1`. Prepare a fresh checkout if needed.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get && lake build 'FormalConjectures.ErdosProblems.«1052»')
python3 replay_lean.py ./formal-conjectures --workers 2 --build ./fresh-build
```

The replay checks the original conjecture hash, compiles the source closure in dependency order, and checks the endpoint’s axiom report. Each worker uses one Lean thread. The default per-worker memory ceiling is 22,000 MiB and can be changed with `--memory`. A full fresh run takes substantial time because every source proof is checked. The same build directory can resume a partial run.

## Replay the numerical traversals

The numerical programs use Python 3.12, SymPy 1.13.1, and Linux resource limits. Each command puts new checkpoints in its own work directory. Use the same worker count to resume a run.

```sh
python3 -m venv .venv
.venv/bin/pip install sympy==1.13.1
.venv/bin/python numerical/ordered_checks.py
.venv/bin/python numerical/positive_control.py
.venv/bin/python run_numeric.py fixed ./fixed-work --workers 4
.venv/bin/python run_numeric.py ordered ./ordered-work --workers 3
.venv/bin/python run_numeric.py certified ./certified-work --workers 2
```

The archive also includes an alternate check of row 2 at exponent 28. To rerun it after creating `certified-work`, use the compulsory base 17.

```sh
.venv/bin/python certified-work/recheck_fixed_certified.py TwelveRefinedR5605c9bdade7 --fast --cells 2:28 --force-prime 17 --seconds 500 --nodes 45000000 --tag p17
```

The supplied `six-prefixes.json` holds the common arithmetic seeds. The divisibility and order hints are finite data inputs. Runtime and memory limits may produce a different numerical frontier on another machine. The audited mask is fixed by the Lean source checks.

The [portable archive](twelve-odd-7fa674525268-nonsquarefree.tar.gz) has SHA-256 `4174ee6da021c126caa2002e7dc4a3e4f61888478c8453a3a655db05e0933d1b`. An independent reader matched all 7,845 manifest entries against the compressed file.
