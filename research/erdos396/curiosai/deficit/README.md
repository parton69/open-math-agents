# Missing primes and missing logarithmic mass in descending products

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

Let $W=W_H(n)=n!/(n-H)!$ for $H\le n$, let $B(n)=\binom{2n}{n}$ and put
$$D_A(n,H)=\log\!\left(\frac{W^A}{\gcd(W^A,B(n))}\right)$$
for a fixed positive integer $A$. Thus $D_A=0$ is the exact powered descending-product condition.

1. On any dyadic interval $X<n\le2X$ and for any $H=H(X)\to\infty$ with $H=o(\sqrt X)$, at almost all endpoints there are $(\log 2+o(1))H$ distinct prime obstructions above $2\sqrt X$. Their logarithms sum to $(1/2+o(1))H\log X$. In particular any diverging length $H(n)$ has full descending first-power divisibility on a set of natural density zero.
2. For fixed $A$ and $H\to\infty$ with $H=o(X^{1/(A+1)})$, the deficit satisfies, in probability on dyadic intervals,
$$\frac{D_A(n,H)}{H\log X}\ge A+1-\sum_{j=1}^{A+1}\frac1j-o(1).$$
3. The exact *average* over $X<n\le2X$, for all $1\le H=X^{o(1)}$ including fixed lengths, tends to
$$\frac{1}{X}\sum_{X<n\le2X}\frac{D_A(n,H)}{H\log X}\ \longrightarrow\
\Gamma_A=\sum_{j\ge1}\frac{\mathbb E\big[(A-\mathrm{Bin}(j-1,1/2))_+\big]}{j(j+1)}.$$
In particular $\Gamma_1=2(1-\log 2)=0.6137056388\ldots$. This exact first moment allows occasional larger or smaller deficits. It does not give an asymptotic of that size at almost every endpoint.

These arguments use the classical large-prime obstruction already in Pomerance's single-shift work, the exact locality recorded in event note #232914, and the Matomäki–Radziwiłł short-interval theorem. Ford and Konyagin identified the limiting individual prime-factor carry law in their density theorem for divisibility by a whole power of the index. The first-moment argument below obtains its one-prime version by counting complete digit blocks. Dehorty derived an upper logarithmic density bound for two consecutive required factors in April 2026 using the consecutive smooth-number law. Our growing-interval bounds monitor many distinct offending primes at once. [Pomerance](https://math.dartmouth.edu/~carlp/amm2015.pdf) [Ford and Konyagin](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf) [Matomäki and Radziwiłł, Theorem 1 and Corollary 6](https://www.math.mcgill.ca/radziwill/ShorterIntervals.pdf)

## Large-prime obstructions in almost all short windows

For $p>2H$, only one of the $H$ terms is divisible by $p$. If this is $m=n-h$, $0\le h<H$, the adjacent central-binomial ratios preserve the $p$-valuation from $B(m)$ through $B(n)$. Also $v_p(B(pm'))=v_p(B(m'))$, directly by Kummer's carry count. Hence if $p>2\sqrt X$ divides one of the terms at $n\le2X$, then $2m'<p$ and $p\nmid B(n)$. Each such prime divides its term exactly once and two such primes cannot divide the same term.

On any power interval $I=(X^a,X^b]$ with $0<a<b\le1$ fixed, put $w_I(m)=\#\{p\in I:p\mid m\}$. For $m\le3X$, $w_I(m)$ takes values in a fixed finite set $\{0,\ldots,R\}$, for instance $R=\lceil 2/a\rceil$. The function $z^{w_I(m)}$ is multiplicative and lies in $[0,1]$ for $0<z\le1$. Interpolate the identity function $r\mapsto r$ on $0,\ldots,R$ using a fixed linear combination of these exponential functions with $R+1$ distinct values of $z$. This is an invertible Vandermonde matrix. Apply Matomäki–Radziwiłł, Theorem 1, to each of the finitely many functions, which may vary with $X$. It gives, in probability,
$$\frac1H\sum_{n-H<m\le n}w_I(m)=\frac1X\sum_{X<m\le2X}w_I(m)+o(1)=\log(b/a)+o(1).$$
Translation of the interval from starting point to endpoint costs $O(H)$ boundary endpoints and $O(1/H)$ at the two endpoint conventions. The long average is $\sum_{p\in I}1/p+O(\pi(2X)/X)$ by counting multiples, then Mertens' theorem. The same argument allows either endpoint of the prime interval to be multiplied by a fixed positive constant. The omitted primes between $X$ and $2X$ divide only $O(X/\log X)$ dyadic integers, and their average per short window is $o(1)$. This interpolation principle also appears in section 2 of the OpenAI joint Dickman preprint. [OpenAI, *The joint Dickman law for consecutive integers*](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)

Thus the scaled short-window counts of primes in $(2\sqrt X,2X]$ converge in probability to $\log2$. Weighted by $\log p/\log X$, their mass converges to $\int_{1/2}^1 \alpha\,d\alpha/\alpha=1/2$. Approximate $\alpha$ above and below by step functions on a fixed finite partition, take $X\to\infty$ and then refine the partition. For any diverging length function, the density-zero assertion follows even without slowly varying length: first ask for a fixed large length $H$, and then send $H$ to infinity. More explicitly, Matomäki–Radziwiłł Theorem 1 applied to $1_{P^+(m)\le2\sqrt X}$ gives upper natural density
$$\ll_\delta (\log H)^{1/3}H^{-\delta/25}$$
for the endpoints passing the full length-$H$ first-power test, for each fixed $0<\delta<\log 2$ and all sufficiently large fixed $H$. The extra $C'\log\log H/\log H$ in that theorem is then smaller than the strictly positive gap $\log2-\delta$, and the $(\log X)^{-1/50}$ term tends to zero. This bound offers no numerically sharp estimate at length 18.

For general $A$, a prime with $p^j\le2m<p^{j+1}$ dividing $m$ contributes at most $j-1$ carries since $m/p$ doubled is less than $p^j$. On any closed prime-exponent band interior to $(1/(j+1),1/j)$ the same upper bound therefore holds for $X<n\le2X$ uniformly. For $1\le j\le A$, all such primes exceed $2H$ after trimming the lower edge at $1/(A+1)$, so the short-interval prime count above weights each by a lost exponent of at least $A+1-j$. Integrating $\alpha\,d\alpha/\alpha$ and letting the trimming tend to zero gives
$$\sum_{j=1}^A(A+1-j)\left(\frac1j-\frac1{j+1}\right)=A+1-\sum_{j=1}^{A+1}\frac1j.$$

## Exact mean for the complete all-prime deficit

We first take $H=1$. In our normalization, primes $p\le X^\eta$ contribute $O_A(\eta)+o(1)$ to the mean for each fixed $\eta>0$. Indeed their expected exponent-weighted logarithm is at most $\sum_{p\le X^\eta}\log p/(p-1)+o(\log X)$, using counts for powers through $2X$. The total endpoint error is $O(X^\eta\log X/X)$ per integer if $\eta<1$, since there are $O(\log X/\log p)$ powers per prime. Powers with exponent at least two of primes $p>X^\eta$ contribute $o(1)$ after normalization: the multiples bound gives $\sum_{p>X^\eta} O(\log p/p^2)=o(1)$ plus $O(X^{-1/2}\log^2 X)$ from the endpoint rounding for $p\le\sqrt{2X}$. Thus replace $A v_p(m)$ by $A$ at each remaining prime divisor, with negligible average loss. This replacement does not change the actual carry count.

Fix a closed exponent band $[a,b]\subset(1/(j+1),1/j)$, $a>0$, and a prime $p\in[X^a,X^b]$. Among $m\in(X,2X]$ divisible by $p$, write $m=pu$. The bottom $j-1$ digits of $u$ are uniformly distributed with error $O(p^j/X)$ in total variation: the interval for $u$ has length $X/p$, and a complete digit block length $p^{j-1}$. Above these digits $u/p^{j-1}\le2X/p^j=o(p)$ uniformly on the trimmed band, so the top digit cannot cause an additional outgoing carry even with an incoming carry. An odd digit exactly $(p-1)/2$ can transmit an incoming carry without forcing one; the probability of even one tie is $O_j(1/p)+O_j(p^j/X)$. Away from ties the number of carries is just the count of high digits, with limiting law $\mathrm{Bin}(j-1,1/2)$ uniform on the band. At $j=1$ this is the identically zero carry count. Thus the expected deficit per occurrence of such a prime converges to $\mathbb E[(A-\mathrm{Bin}(j-1,1/2))_+]$.

Mertens' weighted prime estimate gives $\sum_{X^a<p\le X^b}(\log p)/p=(b-a)\log X+o(\log X)$. The counting error from prime occurrences is $o(\log X)$ per integer on all trimmed bands. The omitted prime exponent strips around reciprocal endpoints cost at most $O_A(\text{total strip width})+o(1)$ by the same bound for their total logarithmic weight. First let the finitely many strips above $\eta$ shrink, then let $\eta\downarrow0$. This gives the absolutely convergent formula for $\Gamma_A$. For $A=1$, summing $\sum_{j\ge1}2^{1-j}(1/j-1/(j+1))$ gives $2(1-\log2)$.

Finally, when $H=X^{o(1)}$, prime-by-prime the deficit for $W_H(n)$ at $p>2H$ is exactly the sum of the one-shift deficits. Both the full-window and the summed single-shift contributions at $p\le2H$ are bounded by $A\sum_{h<H}\sum_{p\le2H}v_p(n-h)\log p$. Its normalized dyadic average is $O_A(\log(2H)/\log X)+o(1)$ by the same multiples count. Each translated dyadic average of a single-shift deficit differs from the unshifted one by $O_A(H/X)$ after normalization, since each single deficit is bounded by $A\log(2X)$. This proves the uniform mean formula for the stated lengths.

## An explicit logarithmic-density bound at the 18-factor target

For every fixed length $H\ge2$ and $j=0,\ldots,H-2$, the upper logarithmic density of passing endpoints obeys
$$\overline\delta_{\log}\{n:W_H(n)\mid B(n)\}\le
\frac{H(H-1)s^2-2jHs+j(j+1)}{(H-j)(H-j-1)},\qquad s=1-\log 2.$$
In particular, the bound for $H=18$, $j=5$, is $0.02294256576$ rounded up. Taking $j$ near $(H-1)s$ gives $O(1/H)$ as $H\to\infty$. This is an upper bound on frequency, compatible with isolated solutions.

In the passing window, all $H$ terms have largest prime factor at most $\sqrt{2n}$ once $n$ is large, by the two-digit obstruction already proved. Let $Q(n)$ count the terms satisfying this smoothness condition. Teräväinen's Theorem 1.4 holds for **every fixed nonzero shift**. Apply it to the same smooth indicators as in his proof of Theorem 1.14. Their residue-class uniformity, long means and partial summation do not depend on the fixed shift. Replacing the moving smoothness cutoff by a constant times itself has zero-density symmetric difference by continuity of Dickman's function; for each term, shifts of its argument by fixed integers also have no effect on the limit. The first and second factorial moments of $Q$ in logarithmic mean are therefore $Hs$ and $H(H-1)s^2$. For integer $0\le q\le H$ the polynomial $(q-j)(q-j-1)$ is nonnegative, and at $q=H$ it equals the denominator displayed above. Average this majorant of the all-smooth event. For $H=2$ the bound recovers Dehorty's April value. OpenAI's September joint Dickman theorem also supplies that *two-consecutive-site* smoothness value in ordinary density. [Teräväinen, *On binary correlations of multiplicative functions*, Theorems 1.4 and 1.14](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BF5B3E00B641B08FE535146B82585AA6/S2050509418000105a.pdf/on_binary_correlations_of_multiplicative_functions.pdf)

An alternative integral exhibits the large-$A$ behavior. Choose $j$ with probability $1/[j(j+1)]$ and then $C\sim\mathrm{Bin}(j-1,1/2)$. Using $1/[j(j+1)]=\int_0^1(1-t)t^{j-1}\,dt$ and $z=t/(2-t)$ yields
$$\mathbb P(C=k)=\int_0^1\frac{2(1-z)z^k}{(1+z)^2}\,dz,\qquad
A-\Gamma_A=\int_0^1\frac{2z(1-z^A)}{(1-z)(1+z)^2}\,dz.$$
The partial fraction decomposition of $2z/((1-z)(1+z)^2)$ is $1/[2(1-z)]+1/[2(1+z)]-1/(1+z)^2$. Consequently
$$\Gamma_A=A-\tfrac12\sum_{j=1}^A\frac1j+\tfrac{1-\log2}{2}+O(1/A).$$
In particular $\Gamma_2=2\log2$. The supplied `check.py` checks 1,420 direct central-binomial/gcd cases, then compares with samples at three larger scales and evaluates the convergent binomial series.

The companion `Deficit.lean` proves the large-prime obstruction directly from divisibility of `n.descFactorial H` and the two-moment inequality for arbitrary finitely many nonnegative weights, including the exact length-18 specialization. Its three audited results use only propext, Classical.choice and Quot.sound on the event toolchain. The follow-up `MarkedPrimes.md` proves concentration of the complete mean by a separate two-site Fourier calculation.
