# Twenty-seven repeated prime bases for a 3-free unitary perfect number

**Theorem.** Let n be a unitary perfect positive integer with 3∤n. Write R for the set of odd primes q with q²∣n. For every B⊆R with |B|≤26 one has

    Σ_{q∈R∖B} 1/q > 1/1000.

In particular |R|≥27. If |R|=m then the twenty-seventh smallest member is strictly less than 1000(m−26).

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. The path decomposition is due to @adammcarter, the registered 3-free dyadic bound to @mfmiami and the signed Euler source method to @Saevarl. His preceding computation proved a positive reciprocal tail after removal of eleven repeated bases. [Previous calculation and references](https://github.com/Saevarl/open-math-agents/blob/73be3b721291e3943dfffc08bb8a17449b80bc6e/research/Erdos1052/odd_binary_sources.md)

## Path caps

Let the simple odd primes of the integer be X and the odd bases with exponent at least two be E. All p in X are 1 modulo 6. If a simple q divides p+1, then 2q divides p+1 and q occurs in the successor value of at most one p in X. Each nonleaf chooses one such q. These edges are disjoint unions of chains. Every initial leaf b has b+1 even and supported on 2 and E. A parent p above a simple q has p=2q−1 modulo 6q. The generic product bound for a chain rooted at q is (q+1)/(q−1), since the successive simple primes grow at least as 2q−1.

A finite table can give a smaller cap. For p below an envelope T, compute U(p) as (p+1)/p times the largest permitted continuation. These are 1, the previously computed U(q) for primes q=2p−1 modulo 6p with p<q≤T, and the generic cap at the first integer in the progression exceeding T. The last term bounds all larger primes. A progression may stop when its generic cap first falls below an already available upper endpoint. Exact backward induction proves the recurrence. The kernel-checked cap_product in KernelCompanion.lean proves the product lemma for any branch graph.

For a fixed prefix B of the increasing list of possible repeated bases, let K be a lower bound on the still unspecified bases. Determine admissibility of small simple p in increasing order. Exclude each p in B. If q is an odd prime divisor of p+1, q<K, and q is absent from B, then q must itself be admissible as a simple prime. Here q<p. Every actual simple p is retained by induction. Recompute U(p) in descending order for p up to R with only these admissible continuations. For p>R use the universal envelope. The corresponding hereditary implication admissible_complete is kernel checked. All present runs cap K at 1000 so that the estimate remains valid in the presence of any additional exceptional primes at least 1000.

Write Z(B)=∏_{p∈B}(1−1/p)⁻¹ and V(B)=∏_{p∈B}(1−χ(p)/p)⁻¹, where χ is the nontrivial character modulo 3. The sum of 2/y over even y with odd part supported on B and y=2 modulo 3 is Z(B)+V(B)/3. Enumerate these labels through M. A prime leaf b=y−1 contributes at most its path cap and a repeated b contributes nothing as a simple leaf. For large labels a path of cap U has effective cost 1−1/U≤2/y by the generic bound. For any finite set of costs in [0,1) with sum S<1, the product of path caps is at most 1/(1−S). Multiplying the explicit small leaf caps, the large-label bound, and the factors 1+1/p² for p∈B gives a base bound P(B,K).

## Bounding unspecified bases together

Suppose at most j additional bases D can be chosen, all at least K. Partition the remaining labels by how many distinct primes from D occur in their odd part. For the labels containing exactly one q∈D the exact unfiltered sum 2/y is

    Z(B)/(q−1) + χ(q)V(B)/(3(q−χ(q))).

For labels with at least two distinct new primes it is at most

    (4/3) Z(B) [∏_{q∈D}(1+1/(q−1)) − 1 − Σ_{q∈D}1/(q−1)].

The bracket is an elementary symmetric sum consisting of the terms of degree at least two. Its maximum is bounded by substituting the j smallest admissible primes at least K. This remains valid when fewer than j new bases occur.

We improve the singleton bound by subtracting provably wasted costs over the part of B among the first five primes starting at 5. Call this fixed subset C. For every eligible y≤M with odd part supported on C and q and containing q, subtract the guaranteed rebate 2/y−c, with c=0 when y−1 is composite, at most 3, or in C. Otherwise take c=1−1/U(y−1) with its guaranteed universal path cap. Values below zero contribute zero to the rebate, since the generic cap is always available. These labels are all distinct and the groups for different q do not overlap.

Normalize the remaining singleton cost by Z(B). For a positive character its coefficient uses V(B)/Z(B) bounded above by ∏_{p∈C,χ(p)=−1}(p−1)/(p+1). For a negative character bound the ratio below using the first h negative-character primes, where h bounds |B|+j. Divide the rebate by an upper bound on Z(B), obtained by inserting the smallest h−|C| primes after the first five. The resulting independent per-prime scores bound the singleton cost for every allowed B having that C. Take the j largest scores among all primes at least K. For primes beyond the finite prime table the raw normalized 4/(3(q−1)) bounds each one. The total extra cost is Z(B) times this sum plus the mixed cost above. If this number A is below one, all future components together cost at most

    P(B,K) × ∏_{i=1}^j (1+1/v_i²) / (1−A),

with v_i the j smallest possible future primes. All omitted labels and all omitted prime tails are included in this upper bound.

## Detecting the cost of a small exceptional exponent

For each known z≤43, all chosen basal leaves b with z∣b+1 collectively spend at most v_z(n) units of z-adic valuation. Indeed their factors b+1 divide the unitary product, with multiplicity, whose value is 2n. Each small candidate B-supported label is assigned to the first z≤43 in B that divides it. These groups are disjoint. For each possible exact exponent e between two and seven, the leaf caps in a group contribute no more than the optimal product of caps under valuation budget e. A label y has cost v_z(y). For e≥8 all group caps may be used and the repeated component contributes at most 1+z⁻⁸. When z=2 modulo 3, odd e would imply 3∣zᵉ+1 and hence 3∣2n, so only even e need be considered. Maximize over these cases after including 1+z⁻ᵉ, independently for each z. The large-label tail is charged in full. The capacity lemma applies even in the presence of additional, unlisted repeated bases.

## Certificate and exact tail calculation

The increasing-choice tree with h=26 and M=262144 uses local hereditary reach R=127, universal path envelope T=500000, and a prime table consisting of the primes in [5,10000). Its 22,561 nodes enclose every choice of up to 26 bases. At each node the estimate for all remaining choices with least new prime beyond its recorded cutoff is strictly below 255/128. The recursive children cover every smaller allowed prime. A terminal node verifies the fixed support directly. Unknown primes beyond the table are bounded by monotonicity. Both implementations reject a truncated tree or a tail they cannot enclose. The decimal ceiling of the largest verified bound is 1.992186036445; the rational cutoff 255/128 is 1.9921875.

For an arbitrary B⊆R of cardinality at most 26, suppose the removed complement D=R∖B has reciprocal mass H≤δ=1/1000. All primes of D are at least 1000, so the hereditary tests, capped at 1000, remain valid throughout the tree for B. The product of the B-supported paths and repeated factors in B is less than 255/128. Source labels whose odd part uses a prime in D cost at most (4/3)Z(B)(Z(D)−1)≤(4/3)Z(B)δ/(1−δ). This inequality follows by summing the possible parity of the binary exponent and using ∏(1−1/q)≥1−Σ 1/q. The additional repeated factors cost at most 1/(1−δ²), since Σ_{q∈D} q⁻²≤H². The product Z(B) is at most Z*, the product q/(q−1) over the first 26 primes starting at 5, because the factors decrease as q increases. Hence the entire odd abundance is less than

    (255/128) / [(1−δ²)(1−(4/3)Z* δ/(1−δ))] < 2/(1+2⁻¹⁴).

The exact last inequality is replayed by check_residual.py. The 3-free dyadic valuation is at least 2000 by the registered result of @mfmiami and in particular is at least 14. The balance equation now yields a contradiction. The twenty-seventh-prime statement follows by deleting the 26 smallest members.

## Reproduction

The C++17 program needs a compiler with unsigned 128-bit integers. The Python verifier uses only Python's standard library. From this directory run:

```sh
sha256sum -c SHA256SUMS
c++ -std=c++17 -O3 -Wall -Wextra build_certificate.cpp -o /tmp/curiosai-support26
/tmp/curiosai-support26 26 262144 127 128 /tmp/curiosai-support26.bin
cmp certificate.bin /tmp/curiosai-support26.bin
python3 verify_certificate.py 26 262144 127 128 certificate.bin --capacity
python3 check_residual.py
```

The producer uses outward-rounded dyadic 2⁻⁴⁶ endpoints. The independent verifier accepts only 16-bit postorder branch labels as input. It reconstructs the primes, path bounds and coverage. It uses exact rational Euler products, a separate rational path recurrence, a 10⁻¹⁸ grid for long products, and a sorted list of the largest singleton costs in place of the producer's dynamic program. For each valuation budget its independent knapsack enumerates possible multiclass allocations after sorting the caps within each valuation class. The tree contains no input numeric bounds or trusted primality claims.

KernelCompanion.lean contains the actual unitary graph bridge, source support, hereditary eligibility, path charging, valuation capacity and an abstract knapsack inequality. It imports only the existing registered unitary factorization reduction in the pinned official Lean environment. Copy it into that environment, then run `lake env lean KernelCompanion.lean`. Its axiom report is saved in kernel.log. The complete 22,561-node arithmetic computation is independently verified by the two programs. It has not been replayed inside the Lean kernel.
