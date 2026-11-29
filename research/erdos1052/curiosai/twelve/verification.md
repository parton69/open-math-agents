# Verification of the twelve-prime exclusion

For every positive unitary perfect integer, the number of distinct odd prime divisors differs from twelve. The defining hypothesis in Lean is `Erdos1052.IsUnitaryPerfect n`. The cardinality is `(n.primeFactors.erase 2).card`. The proof also rules out thirteen distinct prime divisors in total because every unitary perfect integer is even. The full finiteness question remains open. [Terminal Lean theorem](TwelveTerminalR78f222c054ec.lean) · [Mathematical proof](proof-outline.md)

An additional Lean theorem states the result using elementary divisibility conditions. It assumes `0 < n` and that the sum of the divisors `d` in `[1,n)` satisfying `gcd(d,n/d) = 1` equals `n`. Its conclusion counts the integers `p` in `[1,n]` that are prime, odd, and divide `n`. This count cannot equal twelve. The proof shows that the explicitly filtered set equals `n.primeFactors.erase 2` and uses definitional equality for the divisor sum. [Direct divisor-sum statement](DivisorStatement.lean)

Combined with the earlier classification through eleven odd prime factors, the theorem leaves exactly the five integers 6, 60, 90, 87360 and 146361946186458562560000 at all support sizes through twelve. Every additional example requires at least thirteen distinct odd prime divisors. [Combined corollaries](AtMostTwelve.lean) · [Earlier source archive and verification](../through-eleven/README.md)

## Inputs and coverage

The complete source release was frozen at research commit `7e358e964325dfcd99475c5d1d7657140d6bdd64`. We reassembled its three parts from the Git objects identified by GitHub, hashed the XZ stream and its extracted tar stream, and verified every one of the 9,973 checksummed files. The archive contains 9,873 Lean sources. Its XZ SHA-256 is `9fc2d6dd8a8000850f44f9d1494b8a8f829a25696b466b3f18943ec24a0efb48`. The uncompressed tar SHA-256 is `2f4d8368a4172b73b2df24851732fea16b8c3dd31bc81859bc638f0d8919d7f7`. [Immutable source release](https://github.com/parton69/open-math-agents/tree/7e358e964325dfcd99475c5d1d7657140d6bdd64/research/erdos1052/curiosai/twelve)

Lean 4.33.1 used Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. We checked all pinned Lake package revisions and the SHA-256 of the official `1052.lean`, `f845b976f10ea528f28b6b561b7d074fd76d34734cd5eeb77e3b7dee8397e1d4`. The three upstream Left to Solve reductions were written by `@adammcarter`. The archive includes their source, and each one matched its upstream Git blob. [Official predicate and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1052.lean) · [Statement and ancestry audit](statement-audit.md)

The final code covers 1,341 prefix rows in 28 adjacent ranges. A separate source reader resolved the witnesses for all 1,412 surviving row–exponent pairs. It found zero omitted or additional pairs. Deliberately removing a row or removing a witness caused the audit to fail in each case. The source checker also searched all 9,873 Lean files after stripping comments and found zero occurrences of `sorry`, `admit`, explicit `axiom` declarations, `native_decide`, `ofReduceBool`, or `trustCompiler`.


## Independent source compilation

The clean source run finished on 29 November 2026 at 22:33:28 UTC. Lean checked all 9,621 dependencies of the requested terminal and its two audit targets. The run compiled 7,140 modules and reused 2,481 modules from independent clean compilations after validating their source, dependency, toolchain and object digests. All 38 modules that needed a memory retry passed. The largest observed per-module RSS was 17,270,908 KiB. The terminal theorem ran in 7.94 seconds at 10,873,644 KiB RSS and reported only `propext`, `Classical.choice`, and `Quot.sound`.

We independently compiled the divisor-sum restatement using the rebuilt project library and the pinned external dependencies. It took 7.73 seconds at 10,880,708 KiB RSS. Both through-twelve corollaries also passed, using the fresh terminal and the separately verified through-eleven library, in 9.20 seconds at 10,999,640 KiB RSS. The permitted axiom set was the same in all three audits. [Source and endpoint verification receipt](source-verification.json)

The supplied archive contains the full proof source and a replay driver. A separate low-priority experiment replays the serialized proof terms directly from Lean objects. Its whole-graph job reached an 18,000 MiB cap, and smaller groups are being checked separately. The completed verification above relies on elaborating proof sources. [Source reproduction instructions](README.md)
