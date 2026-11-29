# Two consecutive factors divide a polynomial-sized rectangle of binomial coefficients

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Let $\gamma=1/10000$. At ordinary lower natural density greater than $2^{-79}$ one has

$$
n(n-1)\ \bigm|\ \binom{a+b}{a}
\quad\text{for every pair of integers }|a-n|,|b-n|\le n^\gamma.
$$

In particular the same adjacent product divides every central binomial coefficient $\binom{2(n+j)}{n+j}$ for $|j|\le n^\gamma$. The set of centers can also require $P^+(n)\le n^{1/13}$ and $P^+(n-1)\le(n-1)^{1/3}$. The argument starts with the weighted full-pair result and bounds the extra exception by an unconditional high-digit estimate. [Complete adjacent theorem and rational certificate](CompleteAdjacent.md)

## Carries stable under perturbation

Work on $X<n\le2X$ and put $H=(2X)^\gamma+1$, so that both arguments differ from either reference row $m\in\{n,n-1\}$ by at most $H$. At a prime power $p^k$, the contribution to $v_p\binom{a+b}{a}$ is one exactly when the sum of the residues of $a,b$ modulo $p^k$ reaches $p^k$. If $p\mid m$ and its contribution to $v_p\binom{2m}{m}$ is one, the residue $R=m\bmod p^k$ is a multiple of $p$ in $[p^k/2,p^k)$. For odd $p$ this gives $R-p^k/2\ge p/2$ and $p^k-R\ge p$. Thus, for $p>8H$, both perturbed residues stay in the same interval $[p^k/2,p^k)$, throughout the rectangle. Every original carry at that prime survives. On the adjacent theorem's set each row pays its own prime-power demands and the two rows are coprime.

For $p\le8H$ we can guarantee an individual carry throughout the rectangle with a single level $p^k\ge16H$ at which

$$5/8\le \{m/p^k\}\le3/4.$$

Both perturbed fractions then remain strictly between $1/2$ and $1$. Suppose $p\mid m$ and write $m=pu$. The top three digits of $u\bmod p^{k-1}$ determine a subinterval of width $p^{-3}$ containing $\{m/p^k\}$. In any three-digit block the fraction of completely safe subintervals is

$$
\frac{\lfloor3p^3/4\rfloor-\lceil5p^3/8\rceil}{p^3}\ \ge\ \frac1{20}.
$$

For $p=2$ it equals $1/8$. For $p\ge3$ the lower bound follows from $1/8-2/27>1/20$. Disjoint three-digit blocks are independent in a full set of residues of $u$.

## An explicit unconditional exception

Let $D=\log(2X)$ and $j=\lfloor D/\log p\rfloor$. The first $J=j-1$ digits of $u$ have period $p^J\le2X/p$. Ignore the first $I=\lceil\log(16H)/\log p\rceil$ of those digits. Every triple of remaining consecutive digits determines a level $p^k\ge16H$. For all sufficiently large $X$, uniformly in $p\le8H$, one has $j\ge4999$ and $I\le2\gamma(j+1)+1$. Indeed $\log(8H)$ and $\log(16H)$ are each at most $2\gamma D$ eventually. It follows that $J-I\ge3j/4$ and there are at least $\lfloor j/4\rfloor$ disjoint available triples.

On a full period of $u$ the proportion with no safe block is at most $(19/20)^{\lfloor j/4\rfloor}$. Counting full periods and one possible final remainder bounds the number of $u\le2X/p$ with this defect by $(4X/p)(19/20)^{\lfloor j/4\rfloor}$. Thus on each reference row the upper limiting probability of a simple prime $p\le8H$ with no persistent carry is at most

$$
4\sum_{j\ge4999}\left(\frac{19}{20}\right)^{\lfloor j/4\rfloor}
\log(1+1/j).
$$

Indeed the reciprocal-prime mass in each fixed band $(2X)^{1/(j+1)}<p\le(2X)^{1/j}$ tends to $\log(1+1/j)$. To pass to the full sum, those masses are uniformly bounded by an absolute constant: for a lower band endpoint $y\ge2$ the band is in $(y,y^2]$, and a partial summation of the Chebyshev bound suffices. When $y<2$ only primes below four can occur. Dominated convergence is applicable with the geometric majorant. The sum of the two row bounds satisfies

$$
8\sum_{j\ge4999}\left(\frac{19}{20}\right)^{\lfloor j/4\rfloor}
\log(1+1/j)
\le\frac{640}{4999}\left(\frac{19}{20}\right)^{1249}
<2^{-90}.
$$

The first inequality bounds each logarithm by $1/4999$ and counts at most four terms at each integer value of $\lfloor j/4\rfloor$. The last is a rational integer-power comparison, checked in the companion certificate. [Rational and digit-count check](moving_binomials.py)

For repeated primes $p>Y$ dividing either reference row to exponent at least two, the unconditional upper density is $O(1/Y)$ by counting square multiples. For each of the finitely many primes $p\le Y$ the demand $v_p(n(n-1))$ is tight as $X\to\infty$. At that fixed prime the number of available disjoint high blocks tends to infinity. The same complete-period estimate, now bounding the probability that fewer than any fixed $K$ of them are safe by a binomial lower-tail estimate, gives arbitrarily many persistent carries in probability on the row divisible by $p$. This deals with its full multiplicity. Letting $Y\to\infty$ removes the entire repeated-prime exception. The argument gives simultaneous supply at all coefficients of the rectangle by the same safe levels, independently of its number of lattice points.

Subtract $2^{-90}$ from the full-pair lower bound $2^{-78}$ on every sufficiently late dyad in the limiting sense. This proves the claimed $2^{-79}$ ordinary lower density by dyadic summation.

More generally, the same persistence argument works for any fixed finite shifted product, fixed powers of its factors, and any positive-density family which pays each row at its own central binomial coefficient. Take $\gamma>0$ sufficiently small in terms of the original density, number of shifts and powers. At a simple prime with demand $A$ require at least $A$ safe disjoint blocks. The resulting failure bound is a fixed power of $j$ times a geometrically decreasing function of $j$, and the sum over $j\gg1/\gamma$ tends to zero. Fixed primes common to different rows only impose a tight total demand. This applies, for example, to $n^A(n-h)$ and $n(n-h)^A$ at every fixed $A,h\ge1$ by the full-pair theorem.
