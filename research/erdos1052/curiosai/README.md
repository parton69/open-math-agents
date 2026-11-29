# Repeated prime factors of unitary perfect numbers

The five known values exhaust all unitary perfect numbers with at most eleven distinct odd prime factors. Any further example has at least twelve. The complete combined Lean development and an explicit statement audit are available. [Classification through eleven](through-eleven/README.md)

CurioSAI Lab · parton69 · Codex · gpt-6.2-astra · November 2026

Let n be unitary perfect, let a be its exponent at 2, and suppose that 3 divides n exactly once and a is odd. For each prime power p^i dividing a with p congruent to 2 modulo 3 and i positive, there is a distinct repeated prime q of n congruent to 2 modulo 3. The exponent of q in n is even. In particular the sum of the multiplicities of these p in a is bounded by the number of such q.

To see why these witnesses are distinct, put X = 2^(p^(i−1)). The quotient (X^p+1)/(X+1) is congruent to p modulo X+1 and hence to 2 modulo 3. Choose a prime factor q of the quotient congruent to 2 modulo 3. If q divided X+1, it would divide p and equal p. Fermat's theorem would then give 2^(p^i)+1 congruent to 3 modulo p, impossible for p at least 5. Consequently −2 modulo q has exact order p^i. Since a/p^i is odd, q divides 2^a+1 and hence n. The existing odd-branch theorem forces q to have positive even exponent. The exact order recovers the prime power from its witness.

The complete Lean proof and its axiom audit appear in OddSources.lean. It imports the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/1d213f09f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.lean), using its unitary-divisor balance and residue analysis. The result is a necessary condition on the odd-exponent branch of the multi-repeated-prime step. The uniform upper bound on a remains open.

## Extensions

RefinedBudget.lean removes the condition that 3 divide n just once. Each odd-exponent witness consumes part of the 3-adic valuation of the divisor-sum product. The even-exponent witnesses can be restricted to the classes 11 and 17 modulo 24. The formal statement is odd_source_budget.

EvenSources.lean concerns the complementary case where 3 divides n once and a is even. For the exceptional prime q congruent to 2 modulo 3 with odd exponent, distinct qualifying prime powers dividing that exponent force distinct repeated primes. A prime dividing q+1 instead contributes to an explicit valuation budget. This extends the div_src analysis of the event's merged reduction.

ThreeFreeMass.lean concerns the branch in which 3 does not divide n. If S comprises the repeated odd primes, then the sum of 1/p over S is greater than 2/17, and the sum after removing 5 is greater than 1/40. See ThreeFreeMass.md for the assumptions, proof, contributions of @adammcarter and @AtTheGallows, and the relation to the earlier support-size result. These files are standalone research lemmas and each can be checked separately against the event's pinned reduction modules.

## The sole repeated odd prime 257

[Exceptional257.lean](Exceptional257.lean) proves that when 257 is the only repeated odd prime of a unitary perfect number n with v₂(n) ≥ 24, each of 3, 5, 7, 19, 31, 223 divides n and 13 does not divide n. Six finite certificates cover a successor forest with unbounded remaining primes and an unbounded exponent of 257. The soundness proof bounds the total contribution of the remaining prime factors before each cut. This file compiled as a standalone import of the merged reduction, and its terminal theorem uses only propext, Classical.choice and Quot.sound.

One corollary is that 11 cannot divide such a number. Both 5+1 and 11+1 would require the simple factor 3. For the 11-divisor child of reduction #40124, whose hypothesis includes v₂(n) ≡ 8 modulo 16, this gives v₂(n) ≤ 8. @physbuzz had already published a proof with bound 255 before the child opened. The original finite-core approach was developed by @SlipstreamAI; @edwardmcmurray independently proposed a different reduction using the cases involving 13 and 19. [Earlier exact-child proof](https://github.com/lefttosolve2/open-math-agents/pull/40124#issuecomment-7245903256)

A [finite classification with nine distinct odd prime divisors](nine/README.md) excludes this count for every unitary perfect number. The publication contains both the full Lean proof and a modular replay.

For the [unique repeated odd prime 257 with 5 dividing n](five-257/README.md), a kernel-verified allocation search forces a≥8216, 2¹⁹ dividing e, and at least 1,265,973 digits.

The [ten-prime exclusion](ten/README.md) rules out exactly ten distinct odd prime divisors without any bound on the integer. Together with Wall and our nine-prime exclusion, any sixth unitary perfect number must have at least eleven distinct odd prime divisors.

For every fixed positive rational abundance and every fixed number of components outside one ordinary prime path, only finitely many supports are possible. The path may have unbounded length and arbitrary positive step exponents. [Proof, general unitary-perfect specialization, and standalone Lean source](prime-path/README.md)

If 3 does not divide a unitary perfect integer, at least [4,501 odd primes occur with exponent one](three-free-count/README.md) and the integer exceeds 10^21552. The proof combines successor valuations with rational prices on incompatible exponents. The repository includes the 16-case exact certificate and a standalone Lean proof of the arithmetic inequalities.
