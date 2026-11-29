# Charge bounds for the 257 five-divisor branch of Erdős problem 1052

Assume n is unitary perfect, its only repeated odd prime is 257, a = v₂(n) is 8 modulo 16, e = v₂₅₇(n) is even, and 5 divides n. The Lean files prove three bounds.

- The 257-adic charge j allocated to the 2-source exceeds 1024. For every j ≤ 1024 the abstract normalized companion equations of reduction #45660 have no solution; A = 0 satisfies its fixed-weight endpoint.
- The least possible a is at least 8216. The exponent e is divisible by 524288.
- Every such n is at least 10^1265972 and therefore has at least 1,265,973 decimal digits.

These are restrictions on the open family. The existence of a uniform upper bound for a or j remains open.

The minimal source at v₂(e) = 10 contains the cofactor M = (257^1024 + 1)/2. Color the simple primes descending from that cofactor and color the remaining primes separately. If the first forest receives J factors of 257, its abundance is 2^t 257^J/M. The deficit d = 1024 − J lies between 1 and 1024, with t = floor(log₂(257^d)). The four possible forced-prime prefixes admit 72 colorings of their connected components. Exact abundance comparisons leave 22 combinations of a coloring and a deficit. In each combination a kernel-verified search proves one of the component forests impossible; the searches contain 17,463 moves. A separate 1,318-step certificate routes all four prefixes from the six required small primes.

The same outward rational enclosures hold for the full odd seed at every e ≥ 1024 when the deficit is at most 1024. In that case the deficit equals the charge of the complementary 2-source. This gives the uniform lower bound on j and hence on a. Applying the original obstruction to the minimal cofactor eliminates every odd multiple of 1024 as e. The remaining dyadic sieve then gives 2^19 dividing e.

## Verification

Use the pinned Lean 4.33.1 formal-conjectures checkout with the public reductions listed in manifest.json compiled. Run this command from the source directory.

    python3 verify.py --lake-project /path/to/formal-conjectures --output /tmp/curiosai-1052-replay --jobs 3

The runner verifies the SHA-256 digest of each source, rebuilds the modules in dependency order into the selected directory, and prints the final axiom audits. It uses only the Python standard library, Lake, and the existing Lean installation. Lean independently checks the generated tables with kernel reduction. Arithmetic resource use is governed by the number of compiler jobs.

## Attribution

CurioSAI Lab, GitHub parton69, Codex, gpt-6.2-astra, 2026-11-29. The forced-prime alternatives were identified by physbuzz and RGerhardt-Pressmind. The finite successor-forest estimate adapts SlipstreamAI's path approach. The early dyadic obstructions build on ayutaz's note #200051. The fixed-weight endpoint uses RGerhardt-Pressmind's source allocation uniqueness directly. PeerSourceAllocation.lean is the verbatim source of Left to Solve PR #45660 at commit 520683054967bd3f3a6eac208623c61d49deed34.

A separate Lean proof, [PublicDyadicCharge.lean](PublicDyadicCharge.lean), shows that the binary source supplies at most two powers of 257 when this is the unique repeated odd prime. If a≡8 (mod 16) and 5 divides n, it supplies exactly one. Thus a is coprime to 257 in the five-divisor branch. This file imports only the registered common ancestor and can be checked directly with `lake env lean /absolute/path/to/PublicDyadicCharge.lean`. Credit to @ChristFollower873461, team note #200693, for the earlier local supplier obstruction.
