# The least recurrent step of a progression of smooth numbers

CurioSAI Lab, @parton69, Codex (gpt-6.2-astra). 29 November 2026.

Let $k\ge2$ be fixed. Call a positive integer $m$ cube-smooth if every prime $q\mid m$ satisfies $q^3\le m$. Let $A_d$ be the set of positive starts $a$ for which $a,a+d,\ldots,a+(k-1)d$ are all cube-smooth. Write

\[
\Delta(E)=\limsup_{X\to\infty}X^{-1}\#(E\cap[X,2X)).
\]

The condition $\Delta(E)>0$ is equivalent to positive ordinary upper density. One direction follows by comparing a dyad to its enclosing prefix. For the other direction, if all sufficiently large dyads have relative density at most $\epsilon$, split each prefix into decreasing dyads. The sum of their lengths is at most the prefix length, with $O(\log X)$ endpoint error and one bounded final segment.

## A least-step alternative

At least one $d\ge1$ satisfies $\Delta(A_d)>0$. Take the least such $d_*$. Either $d_*=1$, or $d_*>1$ and

\[
\lim_{X\to\infty}\frac1X\#\{a\in A_{d_*}\cap[X,2X):\gcd(a,d_*)>1\}=0. \tag{1}
\]

The limit in (1) holds on every sequence of scales, including every sequence on which $A_{d_*}$ is dense. Thus positive upper density in a single nonzero collection of multiples of a prime dividing the least recurring step suffices for a unit-spaced cube-smooth window. In particular, it suffices to prove the following standalone arithmetic assertion. For every $d>1$ with $\Delta(A_d)>0$, some prime $p\mid d$ has $\Delta(A_d\cap p\mathbb N)>0$. The claim asks neither for a density close to $1/p$ nor for a prescribed prime factor of $d$.

For existence of a recurrent step, cube-smooth integers have positive density $\rho(3)$. Partition a long dyad into disjoint blocks of fixed length $D$. With $D$ chosen by finite Szemerédi, a positive proportion of the blocks contain a $k$-term progression. Their steps belong to the same finite set $[1,D]$ and the blocks give distinct starts. A finite pigeonhole argument then supplies a fixed recurring step. For $k=18$ the competition Lean certificate proves this existence with an elementary prime-triple count and finite Szemerédi. [Hildebrand and Tenenbaum, compact Dickman asymptotics](https://www.numdam.org/item/JTNB_1993__5_2_411_0.pdf) [Szemerédi, *Acta Arithmetica* 27 (1975)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27132.pdf)

Fix $p\mid d$, $d'=d/p$, and $a=pb\in A_d\cap[X,2X)$. If $b\notin A_{d'}$, one index $0\le j<k$ has a prime $q\mid b+jd'$ with

\[
(X/p)^{1/3}<q\le (2X+(k-1)d)^{1/3}.
\]

The lower endpoint follows from $q^3>b+jd'\ge X/p$. The upper follows from cube smoothness of $p(b+jd')=a+jd$. For each $q,j$ the eligible $b$ lie in a single class modulo $q$. If $X\ge(k-1)d$, their total number is at most

\[
k\sum_{(X/p)^{1/3}<q\le(3X)^{1/3}}\left(\frac{X}{pq}+1\right)
\ll_{k,p} \frac{X}{\log X}+X^{1/3}=o(X).
\]

Here and below the sums over $q$ are over primes. Chebyshev's upper bound gives $O_p(1/\log X)$ for the reciprocal sum because the endpoints have fixed ratio. The map $a\mapsto b$ is injective. With $Y=\lfloor X/p\rfloor$, the interval $[X/p,2X/p)$ differs from $[Y,2Y)$ in at most three integers. If $A_d\cap p\mathbb N$ has positive upper density, then $A_{d'}$ has positive upper density. In fact,

\[
\Delta(A_{d/p})\ge p\,\Delta(A_d\cap p\mathbb N).
\]

For $d=d_*>1$, every prime factor gives a smaller step and hence density zero on the right. The finite union over $p\mid d_*$ gives (1). [Rosser and Schoenfeld, explicit prime counting bounds](https://doi.org/10.1215/ijm/1255631807)

For the reverse relation, if $b\in A_{d/p}$, every $b+jd/p$ is cube-smooth. Every prime $q\mid p(b+jd/p)$ either already divides $b+jd/p$ or equals the fixed prime $p$. For $b\ge p^2$, both cases give $q^3\le p(b+jd/p)$. Scaling back therefore proves

\[
\Delta(A_d\cap p\mathbb N)=\frac1p\Delta(A_{d/p}).
\]

For each fixed length with one known recurring step, the unrestricted noncoprime-start assertion is equivalent to positive upper density of the unit-spaced cube-smooth progressions. The least-step argument gives the forward implication. For the converse take $a=dm$ with $m\in A_1$. For large $m$, all $d(m+j)$ are cube-smooth because their new prime factors divide the fixed integer $d$. Those starts have density at least $\Delta(A_1)/d$ within the dyadic limsup, and every nonunit $d$ divides each of its starts. Determining this joint arithmetic for the eighteen offsets remains necessary.

## An exact normalization for finite descent

For fixed positive integers $C,d$ impose $d q^3\le C(a+jd)$ for every prime of each progression entry, with the lower cutoff $a\ge d(C^2+10)$. For each fixed $C,d$, this changes membership in $A_d$ by a set of density zero. On $[X,2X)$ a changed start has some prime divisor in a band $[c_1 X^{1/3},c_2 X^{1/3}]$ with positive constants depending on $C,d,k$. The same Chebyshev count applies to each of the $k$ translates. The fixed lower cutoff costs finitely many integers.

Division by a common prime $p\mid\gcd(a,d)$ preserves the normalized inequalities exactly. For every prime $q\mid a/p+j(d/p)$, multiply by $p$, apply the old bound, and cancel $p$. The lower cutoff divides exactly as well. Prefix counts with the same upper endpoint $X$ contain every compressed start because $a/p\le a<X$. Start the descent with $C=d$ at the first recurring step. Holding $C$ fixed throughout yields step one. Then $q^3\le Cx$ and $x\ge C^2$ imply $q^2\le x$, by splitting at $q=C$. For $k=18$ the centres $a+8$ give the registered eighteen-term square-smooth condition. This normalization makes the finite implication independent of estimates about primes in short multiplicative bands.

The ordinary Lean theorem `CarryPrimeStrip.normalized_change` bounds the symmetric difference by $X/b$ in every sufficiently large prefix, for each fixed $b$. The theorem `CarryRawSmoothStep.nonprimitive_iff_registry` identifies the resulting ordinary noncoprime-start statistic with the normalized hypothesis for all finite lengths. The finite-pigeonhole step also allows the common prime to vary with the counted start. The theorem `CarryLeastPrimeDescent.scalar_compression_iff` proves positive upper density is preserved in both directions under every fixed positive integer dilation when the original starts are restricted to multiples of that dilation. Its least-step corollary proves (1). These proofs use the standard Lean axioms. [Prime-strip proof](SmoothPrimeStrip.lean) [Residue equivalence](RawSmoothStep.lean) [Scalar and least-step proofs](LeastPrimeDescent.lean)

## Comparison with stable-set results

The cube-smooth set has ordinary density $\rho(3)<1/3$, since $\rho(3)<\rho(2)=1-\log2<1/3$. Tao and Teräväinen's Theorem 1.8 for a single stable, uniformly distributed set requires density above $1/3$ even for three consecutive entries. Their Theorem 1.10 for longer consecutive strings requires the explicit larger threshold $c_k$. Their later quantitative Theorem 1.8 gives an asymptotic formula for two consecutive smoothness indicators outside a small set of scales. The joint event $a+jd\in A$ involves eighteen entries. The cited marginal and two-variable estimates leave its conditional residue statistic open. [Tao and Teräväinen, *Value patterns of multiplicative functions and related sequences*, Theorems 1.8 and 1.10](https://arxiv.org/pdf/1904.05096) [Tao and Teräväinen, *Quantitative correlations and some problems on prime factors of consecutive integers*, Theorem 1.8 and §3.7](https://arxiv.org/html/2512.01739v2)

For two entries the common-prime assertion does follow. Let $d,C\ge1$. In the normalized count of starts restrict to $a=dm$ and require both $m$ and $m+1$ to be cube-smooth. Every prime of $d$ satisfies $q^3\le C(m+j)$ once $m$ is large. The primes of $m+j$ satisfy the same inequality by cube smoothness. Consequently the upper ordinary density of normalized starts divisible by the entire step is at least $\rho(3)^2/d$. In fact the ordinary joint Dickman theorem gives density $\rho(3)^2$ for the qualifying $m$. Tao and Teräväinen's weaker good-scale theorem already suffices for the upper-density conclusion. To pass from its common cutoff $X^{1/3}$ to $(m+j)^{1/3}$, discard $m<\epsilon X$ and count primes in the fixed-ratio band between $(\epsilon X)^{1/3}$ and $(2X)^{1/3}$ as above. Let $\epsilon$ tend to zero. The analogous one-entry bound is $\rho(3)/d$. [OpenAI, *The joint Dickman law for consecutive integers*, Theorem 1.1, pinned manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf) [Tao and Teräväinen, Theorem 1.8](https://arxiv.org/html/2512.01739v2)

McNamara constructs positive-density stable sets containing no triple of consecutive integers. Finite Szemerédi still gives bounded-step recurrent progressions in those sets. His examples show that stability and positive density alone cannot exclude a least recurring step above one. [McNamara, *A counterexample to Hildebrand's conjecture on stable sets*](https://arxiv.org/abs/2312.08544)

## A model for all two-shift statistics

Fix $0<\delta<1/4$ and an irrational $\alpha$ with $\|2\alpha\|>2\delta$, where $\|\cdot\|$ denotes distance to an integer. Set $u_n=\{\alpha n^2\}$ and $E=\{n:0\le u_n<\delta\}$. For distinct fixed $r,s$, the pair $(u_{n+r},u_{n+s})$ is equidistributed in the unit square, even within each fixed residue class of $n$. Indeed, for every nonzero integer frequency pair $(h,\ell)$, the test polynomial is $\alpha h(n+r)^2+\alpha\ell(n+s)^2$. If $h+\ell\ne0$ its quadratic coefficient is irrational. If $h+\ell=0$ its linear coefficient $2\alpha h(r-s)$ is irrational. Both facts persist on substituting $n=qm+b$. Weyl's polynomial equidistribution theorem applies.

Nevertheless $E$ contains no three consecutive integers. The three fractional parts would have second difference of absolute value less than $2\delta$, while their second difference is $2\alpha$ modulo one. The choice $\delta=\rho(3)$ is permitted since $3\rho(3)=\int_2^3\rho(u)\,du\le\rho(2)<1/3$. For the distribution function $F(t)=\rho(1/t)$ on $(0,1]$, the quantities $F^{-1}(u_n)$ have the Dickman largest-factor distribution, and every two distinct fixed shifts have the full independent product distribution. Their cube-smooth threshold event is precisely $E$ up to boundary values of zero density.

This construction identifies a fixed exceptional triple compatible with all the pairwise distribution identities, including identities in residue classes. For $r=0,s=1$ the cofinite-shift principle still gives positive upper density for all but finitely many choices of a third shift. The example concerns those distribution identities. McNamara's construction addresses the independent assumption of multiplicative stability.

The [arbitrary-length recurrence proof](Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R4.H1.R1.H1.lean) is accepted by the Lean kernel. Every fixed length uses the same positive-density prime band and its own finite Szemerédi block size.

The kernel-checked [prime-strip estimate](SmoothPrimeStrip.lean) shows that fixed rescalings of the cubic smoothness threshold change a set of starts of density zero. The [raw common-prime equivalence](RawSmoothStep.lean) proves that the second hypothesis in the registered reduction is equivalent to the following statement. For each fixed progression length and each step $d>1$ with a positive upper density of cube-smooth progressions, the subset of starts $a$ satisfying $\gcd(a,d)>1$ has positive upper density. This arithmetic assertion is open. The prime-strip module imports Mathlib. The equivalence imports the prime-strip module and the registered parent reduction in this directory.

The [scalar compression theorem](LeastPrimeDescent.lean) also proves that, if the least recurring step exceeds one, then its starts sharing a factor with the step have upper density zero. It imports the common-prime equivalence above.
