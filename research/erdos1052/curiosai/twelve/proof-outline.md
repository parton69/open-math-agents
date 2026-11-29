# Twelve odd prime divisors in Erdős problem 1052

The fixed-support statement is

```lean
∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≠ 12
```

The official predicate requires a positive integer to equal the sum of its proper unitary divisors. The odd support counts each odd prime once, whatever its exponent. The original Erdős question asks whether the full set of unitary perfect integers is finite. [Pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1052.lean)

## From unitary divisors to a finite problem

A unitary divisor takes all or none of each prime-power component of an integer. Summing over the resulting subsets shows that unitary perfection is equivalent, for a positive integer, to the product of the component successors being twice the integer. With twelve odd components, a unitary perfect integer must be even. Write it as \(2^a\prod_{j=1}^{12}x_j\), where the \(x_j\) are powers of distinct odd primes. Then

\[
(2^a+1)\prod_{j=1}^{12}(x_j+1)=2^{a+1}\prod_{j=1}^{12}x_j.
\]

The twelve even successors show that \(a\ge 11\). Wall used bounds on the least unknown component to prove a lower bound of nine odd components for a new unitary perfect number. Maciejewski has studied bounded component configurations while tracking the factor \(2^a+1\). [Wall, 1988](https://www.fq.math.ca/Scanned/26-4/wall.pdf) · [Maciejewski, 2026](https://arxiv.org/abs/2605.20475)

After some components have been chosen, write the abundancy required of the remaining components as a reduced fraction \(P/Q\). If \(x=x_1<\cdots<x_k\) and \(k\ge2\), then

\[
1+1/x < P/Q=\prod_{j=1}^k(1+1/x_j).
\]

This gives \(x>Q/(P-Q)\). In the other direction, \(1-Q/P\le\sum_j1/(x_j+1)\le k/(x+1)\). One convenient integer upper bound used in Lean is \(U=1+\lfloor kP/(P-Q)\rfloor\). Branching over admissible prime powers between such bounds and updating the reduced fraction yields the checked prefix table. Every candidate produces one of 1,341 six-component prefixes, an exponent \(a\) within a proved bound, and an ordered tail of six odd prime powers. The exact decomposition of the original integer is carried through the proof.

## Necessary components and exhaustive branches

The tail identity is \(Q\prod_j(x_j+1)=P\prod_jx_j\). Since \(P,Q\) are coprime, \(Q\mid\prod_jx_j\). Every prime \(p\mid Q\) must therefore be the base of exactly one tail component. If that component is \(z=p^e\), removing it changes the required ratio to \(Pz/[Q(z+1)]\), reduced by its gcd. The remaining list still has distinct prime bases and retains its lower bound and finite upper limit. Repeating this step decreases the number of remaining components.

Known prime divisors, or just coprime nontrivial divisors, constrain how the remaining components can be assigned. For example, consider three ordered components \(x<y<z\) and two coprime divisors \(d,e\) of \(Q\). At least one divisor is coprime to the prime power \(z\), so \(xy\ge\min(d,e)\). It follows that \(y,z\ge B=\lceil\min(d,e)/U\rceil\). If the current lower bound for \(x\) is \(L\), a necessary condition is

\[
P L B^2\le Q(L+1)(B+1)^2.
\]

The formal three-component lemma certifies the contradiction when the reverse strict inequality holds. Other branches use the number of distinct bases, the product of required lower bounds, and the remaining powers of two or odd primes that the successors must supply. Primality witnesses and integer inequalities are checked individually by Lean.

Exponent branches are finite. A previous prime base \(q\) gives a forbidden divisor \(q^{v_q(P)+1}\) for a prospective successor. A residue certificate \(p^t\equiv1\pmod b\) and \(p^r\equiv-1\pmod b\) excludes every exponent \(e\equiv r\pmod t\) if \(b\) is forbidden. The dyadic budget also reserves a factor of two for each of the other odd successors. Lean proves that every actual exponent appears among the branches retained after these tests. An integer search program supplies the choices of primes, divisors, ranges and residue classes.

For two remaining components, setting \(A=P-Q\) gives \((Ax-Q)y=Q(x+1)\). Thus an integer candidate \(x\) determines its partner exactly, and \(y>x\) implies \(Q/A<x\le 2Q/A\). A genuinely realizable tail with ratio \(8/5\) and components \(3,5\) serves as a positive control for this endpoint.

## Certification boundary

The theorem `OMA.ComponentSearch.RefinedR78f222c054ec.twelve_refined_cases` places every candidate in one of 1,412 surviving prefix–exponent pairs. The terminal assembly uses an ordinary Lean theorem excluding each surviving pair. For each of the 1,341 rows, Lean verifies that the listed exclusions cover every set bit of the pinned row mask. It combines the rows into 28 adjacent ranges and checks their union covers the entire index interval. Applying `no_twelve_odd_prime_divisors_of_residual_coverage` to this coverage proves the displayed statement. The theorem can be located under `OMA.ComponentSearch.RefinedR78f222c054ec.no_twelve_odd_prime_divisors`.

There is an equivalent total-support formulation. Every unitary perfect integer is even. Since 2 belongs to its prime-factor set, erasing 2 decreases the cardinality by exactly one. Thus the absence of a unitary perfect integer with twelve odd prime divisors also excludes one with thirteen prime divisors in total. This concerns one cardinality in the general finiteness problem.

CurioSAI Lab conducted the fixed-support search and formalization under Maurizio Parton's GitHub account `parton69`, with Codex and primary model `gpt-6.2-astra`. All three archived Left to Solve ancestor reductions credit `@adammcarter`. Their sources match the corresponding upstream Git blobs byte for byte. The last ancestor supplies the component product identity and the evenness theorem. [Upstream reduction source](https://github.com/lefttosolve2/open-math-agents/blob/18841b0b9469b62c2cdfc760d6bf426f1c437af9/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean)
