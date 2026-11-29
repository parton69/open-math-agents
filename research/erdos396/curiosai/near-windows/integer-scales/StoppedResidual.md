# One residual prime below the eleventh root

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

At ordinary lower natural density exceeding $2^{-405}$ the endpoint $n$ is $n^{1/55}$-smooth and divides $B(n)=\binom{2n}{n}$. Its neighbor $n-1$ is $(n-1)^{1/11}$-smooth, and the whole missing divisor
$$R_2(n)=\frac{n(n-1)}{\gcd(n(n-1),B(n))}$$
is either $1$ or a single prime $\le(n-1)^{1/11}$. The conclusion holds in the other orientation as well, with the completely paid row interchanged and prime sizes measured on their own rows. The earlier half-budget quadratic majorant reached the eighth root. Here a prime-by-prime stopping rule spends the remaining budget after observing the sizes of the preceding choices. [Earlier eighth-root result and conditional carry moments](../Katai.md)

## A stopped factorial majorant

Work on $X<n\le2X$ and initially use the common cutoff $X^{1/u}$ to define $S_u$. Condition on $S_v(n)$ for a fixed $v$, whose limiting mass is $\rho(v)>0$. Select an unordered $k$-tuple of distinct deficient primes of $n-1$ bounded by $X^{1/u}$, with normalized sizes $x_i=u\log p_i/\log X$. Put $c=u/2$, $s=\sum x_i$ and $y=c-s$. We use $u\ge2k+2$. The one-row marked moment against the opposite unmarked shape is available for every tuple of normalized total size at most $c$. The harmonic intensity of one tagged bad prime in these units is
$$d\mu_u(x)=2^{1-\lfloor u/x\rfloor}\,\frac{dx}{x},\qquad 0<x\le1.$$
Distinct marked primes have product intensity in that budget. [Conditional factorial law](../Katai.md)

Attach a tree of ordered distinct further prime divisors $q$ of the same row, different from all selected primes and individually of normalized size $z=u\log q/\log X\le1$. If a branch has remaining budget $y<1$ or reaches a fixed depth $L$, stop there with weight one. Otherwise sum over its possible next primes, giving each a multiplicative weight $z/(c+y)$ and decreasing $y$ by $z$. Use the sum of products of edge weights over leaves as the charge of the marked $k$-tuple. At every transition $y\ge1$, so every individual next choice fits and every resulting tuple lies in the allowed half-budget. These are fixed finite sums of marked factorial statistics at depth $L$, once a positive lower cutoff is imposed. Their stopping boundaries are hyperplanes of harmonic measure zero.

On $S_u(n-1)$ the remaining distinct-prime log mass at a node is $c+y+o(1)$ in the normalized units. In fact the total mass before any selection is $u+o(1)$ after discarding small-prime and repeated-prime-power log mass, and the spent mass is $c-y$. More explicitly, fix a tolerance $\delta>0$ and depth $L$ first. The expected normalized log mass lost to all prime powers beyond their first occurrence is $o(1)$, and that from primes of exponent below $\eta$ is $O_u(\eta)+o(1)$ by prime reciprocal summation. Markov's inequality permits deleting the event of lost mass exceeding $\delta$, at a cost tending to zero as $X\to\infty$, then $\eta\downarrow0$. Deficient primes below the cutoff have vanishing probability as well. All these statements persist conditioned on the fixed positive-mass event $S_v(n)$. Trimming finitely many reciprocal edges makes the digit tests unambiguous and can be removed on the same limiting order. [Small-prime bounds for genuine prime powers](../MomentTails.md)

On the retained smooth event the sum of outgoing edge weights at every expanding node is at least $1-\delta/c-o(1)$. Backward induction through at most $L$ edges therefore gives charge at least $(1-\delta/c-o(1))^L$ whenever a marked tuple exists. Letting the cutoff errors and then $\delta$ vanish at this fixed $L$ majorizes $\Pr(S_u(n-1),C(n-1)\ge k\mid S_v(n))$ by the limiting expected sum of charges. Here $C(m)$ counts all deficient prime bases of the integer at its own central binomial coefficient.

Under the marked factorial law the harmonic intensity of an unmarked companion is $dz/z$. Its edge weight cancels the numerator, so the expected charge for fixed tagged sizes is $K_L(c-s)$, where $K_0(y)=1$ and
$$K_{L+1}(y)=\begin{cases}1,&0\le y<1,\\ (c+y)^{-1}\displaystyle\int_{y-1}^{y}K_L(t)\,dt,&y\ge1.\end{cases}$$
Finite-depth integration after cutoff exhaustion is justified either by integrability of the finitely many path weights or by dominated convergence in these integrals. All denominators are at least $c$. The function $K_L$ is nonincreasing in $y$ and in $L$. Its limit $K$ satisfies the same recurrence and is the unique bounded solution with terminal value one, since the update on $y\ge1$ is a contraction with factor $1/(c+1)$. Sending $L\to\infty$ gives
$$\limsup\Pr(S_u(n-1),C(n-1)\ge k\mid S_v(n))\le
\frac{1}{k!}\int_{(0,1]^k}K\left(c-\sum_i x_i\right)\prod_i d\mu_u(x_i).$$
If applying the weight on ordered bad tuples, divide by $k!$. The proof does not require a uniform estimate for a fixed large prime tuple or a for-growing-depth arithmetic simplex.

## Rational evaluation for $u=11$, $k=2$

The monotone left-endpoint sum in the recurrence gives the upper grid bound $K(i/G)\le\sum_{m=i-G}^{i-1}K^+(m/G)/(cG+i)$, starting with $K^+=1$ at $i<G$. Upper-bound the tagged prime mass in each mesh cell using $\log(b/a)\le b/a-1$ on intersections with the separate reciprocal bands. Put the geometric tail $j>65$ in a cell covering its largest possible size. Rounding each prime size upwards decreases $y$ and therefore majorizes $K(y)$. The companion script propagates these bounds by integer arithmetic with outward rounding, and uses right-endpoint lower sums for the Dickman recurrence. It gives
$$\rho(11)>6.62945\,10^{-13},\qquad
\tfrac12\iint K(11/2-x-z)\,d\mu_{11}(x)d\mu_{11}(z)<6.06466\,10^{-13}.$$
The probability of any first-row failure conditional on $S_{55}(n)$ is at most $56\,2^{-54}<3.109\,10^{-15}$ in the limit: $w(\alpha)/\alpha\le(j+1)2^{1-j}$ on band $j\ge55$, and the one-row log sizes sum to one. The independent unmarked consecutive-profile law supplies $\rho(11)$ for conditional $S_{11}(n-1)$. Subtracting the two previous exceptional estimates leaves more than $5.337\,10^{-14}$ of this conditional measure. Finally $\rho(55)>2.5634\,10^{-109}$, so the unconditional density exceeds $1.36\,10^{-122}>2^{-405}$. [Rational certificate](stopped_pair.py) [Joint Dickman law, §11.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)

For completeness, away from a zero-density set all large prime divisors of either row that are actually deficient occur to valuation one. Fixed-prime demands of the two-term product are tight while the binomial supply diverges in probability. For $p>2$ dividing $n-1$, the valuations of $B(n)$ and $B(n-1)$ coincide by Legendre's formula. This transfers the at-most-one obstruction to the original full product with its true multiplicities. Dyadic summation supplies the lower ordinary natural density and changing the cutoff from $X^{1/u}$ to the row's own power only alters vanishing boundary strips. [Full transfer](../SmallRemainder.md)

## A secondary term for arbitrarily small prime-size exponents

For all sufficiently large fixed integers $u$, one can use
$$k=\left\lceil\frac{\log u+\log\log u+3}{2\log 2}\right\rceil.$$
At positive lower ordinary density the first row is completely paid and as smooth as any sufficiently large prescribed parameter $v$ requires, while the second $u$-smooth row has at most $k-1$ deficient prime bases. Its entire missing divisor is at most $n^{(k-1)/u}$. This gives an explicit secondary term beyond the earlier $k=\lceil(1/2+\eta)\log_2u\rceil$ for every fixed $\eta>0$.

For $c=u/2$ large put $r(t)=\log(c+t)+\log\log(c+t)$ and $H(y)=\exp(-\int_1^y r(t)\,dt)$. This is at least one for $y<1$. For $y\ge1$ the monotonicity of $r$ gives $H(s)/H(y)\le\exp((y-s)r(y))$ on $y-1\le s\le y$. Since $e^{r(y)}=(c+y)\log(c+y)\le(c+y)r(y)$, the integral update for $K$ at $H$ is at most $H$. Contraction or monotone comparison on the bounded interval $[0,c]$ proves $K(y)\le H(y)$. All tags have size at most $1$, hence $y\ge c-k$, and $\mu_u((0,1])\le4\,2^{-u}/u$.

For $k=O(\log u)$ direct integration gives
$$\int_1^{c-k}r(t)\,dt=\tfrac u2\big(\log u+\log\log u+\log2-1+o(1)\big).$$
The average of $\log(c+t)$ on $0\le t\le c$ is $\log c+2\log2-1$, and the average of $\log\log(c+t)$ is $\log\log u+o(1)$. The endpoint segments omitted cost $O((k+1)\log u)=o(u)$. Thus the negative logarithm of the conditional $k$-bad bound is at least $uk\log2+\int_1^{c-k}r(t)dt$. For the displayed $k$ this exceeds $u(\log u+\log\log u+1+\tfrac12\log2+o(1))$.

An elementary lower estimate for $\rho(u)$ suffices: in $s\rho(s)=\int_{s-1}^s\rho(t)dt$, integrate just $[s-1,s-1+\delta]$, with $\delta=1/\log u$ and $1<s\le u$. Iterating $\rho(s)\ge(\delta/u)\rho(s-1+\delta)$ to $s\le1$ gives $-\log\rho(u)\le u(\log u+\log\log u+1+o(1))$. The conditional bad bound is consequently $o(\rho(u))$. Taking a sufficiently large fixed $v$ pays the first row while preserving positive lower ordinary density. If using the classical de Bruijn asymptotic $-\log\rho(u)=u(\log u+\log\log u-1+o(1))$, the additive constant $3$ in the formula for $k$ may be replaced by any constant strictly greater than $-1-\log 2$. [Hildebrand and Tenenbaum, Corollary 2.3](https://www.numdam.org/item/JTNB_1993__5_2_411_0.pdf)
