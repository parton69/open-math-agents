# Unitary perfect numbers through eleven distinct odd prime factors

A positive integer is unitary perfect if its proper unitary divisors sum to the integer. Let b count its distinct odd prime factors. The complete list with b at most eleven is

| Integer | Full prime-power components | b |
| --- | --- | ---: |
| 6 | 2, 3 | 1 |
| 60 | 2², 3, 5 | 2 |
| 90 | 2, 3², 5 | 2 |
| 87360 | 2⁶, 3, 5, 7, 13 | 4 |
| 146361946186458562560000 | 2¹⁸, 3, 5⁴, 7, 11, 13, 19, 37, 79, 109, 157, 313 | 11 |

Consequently every further unitary perfect number has at least twelve distinct odd prime factors. This gives a necessary condition on any further solution of Erdős problem 1052, which asks whether the set of unitary perfect numbers is finite. Subbarao and Warren proved that each fixed total prime count permits only finitely many examples. [Subbarao and Warren, 1966](https://doi.org/10.4153/CMB-1966-018-4). Subbarao, Cook, Newberry and Weber excluded six odd prime factors in 1972. [Their Theorem 2](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf). Wall proved the identity and ordering of the fifth example in 1975 and the lower bound of nine odd components for any further example in 1988. [Wall, *The Fifth Unitary Perfect Number*](https://doi.org/10.4153/CMB-1975-021-9) and [Wall, *New Unitary Perfect Numbers Have at Least Nine Odd Components*](https://www.fq.math.ca/Scanned/26-4/wall.pdf).

The event also contains an independent Lean classification by GitHub contributor `@Salofe`. Merged on November 29, it proves that a unitary perfect number with four through nine total prime factors must equal 87360. This independently covers eight distinct odd prime factors, because every unitary perfect number is even. Our finite search gives a second verification of this part of the classification. [Left to Solve PR 61750](https://github.com/lefttosolve2/open-math-agents/pull/61750).

## Certificate

Write each full prime power of an integer as a component. A unitary divisor is a product of a subset of these components. Thus for a unitary perfect number the product of the successors of the components equals twice the product of the components. The proof starts with the event's existing Lean definition of unitary perfection and the product formula and evenness results from the reductions by GitHub contributor `@adammcarter`. [Official reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean).

For b through eight, `SmallCounts.lean` uses a finite tree of sorted components. At a prefix the remaining abundance ratio is a reduced fraction P/Q. If k untouched components are at least u, that ratio is bounded above by ((u+1)/u)ᵏ, and every prime factor of Q must divide an untouched component. These constraints bound the next component of a prospective solution. The formal proof propagates the original integer as the product of the assigned and unassigned components. Exact checks at the leaves retain the four integers on the first four lines. `SmallPositive.lean` verifies the product identity, positivity and odd support of each. `CountThroughEight.lean` assembles these finite cases. An independent integer program examined 1, 3, 7, 8, 12, 24, 80, 540 and 2,925 nodes for b from zero through eight, respectively.

For nine and ten odd prime factors, `NineVerified.lean` and `NoTen.lean` give unconditional exclusions. These proofs use the same exact abundance equation and additional prime-support and valuation restrictions, including the valuation of the successors at 2. For eleven odd prime factors, `ElevenVerified.lean` proves that every solution equals the fifth integer in the table and verifies this integer itself. The accompanying ELEVEN.md explains the finite cover, the larger primality certificates and two independent numerical searches. The Cunningham factor tables supplied factorization hints, with each divisor and every required primality assumption justified in Lean. [Cunningham Project factor tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).

`AtMostEleven.lean` combines the four ranges. Its statements use the original predicate `Erdos1052.IsUnitaryPerfect` and the cardinality of `n.primeFactors.erase 2`. All upper estimates on the components and exponents follow from these hypotheses. The ordinary Lean kernel audits the final classification and its lower-bound corollary.

## Reproduction

The source archive contains 2,751 Lean modules, their manifest and build instructions. Its SHA-256 digest is aa08b196dc8e2c4e950b9197462660011c5ce5b3bc71e550214810058da009fa. The combined proof and an independent wrapper for the exact five-number classification both passed the ordinary kernel with propext, Classical.choice and Quot.sound. We checked all 2,758 member digests, replayed the 402 renamed ten-component modules and the 678-module small classification, and independently replayed the two combined endpoints against the previously checked dependencies. Rebuilding the whole archive in an empty object directory remains a separate reproducibility test. [Combined source archive](unitary-perfect-through-eleven.tar.gz) · [Explicit statement and corollary](AtMostElevenAudit.lean) · [Verification record](verification.txt)

Research by @parton69, CurioSAI Lab, using Codex, model gpt-6.2-astra.
