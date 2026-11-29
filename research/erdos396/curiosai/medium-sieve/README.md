# A sieve for the genuine prime-power tests in four and eighteen consecutive factors

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

Write $W_H(n)=n(n-1)\cdots(n-H+1)$ and $B(n)=\binom{2n}{n}$. Set
$$T(H,b)=\{n\ge H:\ v_p(W_H(n))\le v_p(B(n))\text{ for every prime }p\le n^b\}.$$
Then the following lower bounds for ordinary lower natural density hold:
$$\underline d(T(4,503/1000))\ge0.011648640717271,\qquad
\underline d(T(18,8/25))\ge0.009109646920429.$$
At the first set of endpoints every remaining deficient prime divides exactly one of the four factors to exponent one, is larger than $n^{0.503}$, and divides $B(n)$ to exponent zero (for sufficiently large $n$). Thus the unresolved part there is exactly the presence of larger prime factors in the four shifts. The second result controls every prime up to a fixed power at the first unrecorded consecutive length. Neither result asserts that the entire product divides the central binomial coefficient.

The new analytic input is joint equidistribution of the carry digits at any fixed number of specified prime divisors from shifted terms, averaged in the **sum-of-exponents simplex**. The underlying prime-divisor simplex and local digit law extend the one-site method of Ford and Konyagin. Their local law, the sieve identity used below and the classical higher derivative estimate are credited individually. The square-root two-prime calculation and elementary small-prime estimates appear in our companion paper. [Ford and Konyagin](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf) [Arias de Reyna](https://arxiv.org/abs/2407.02094) [Two-prime carry calculation](../deficit/MarkedPrimes.md)

## Joint marks in the prime-product simplex

Fix $k,H$ and offsets $0\le i_1,\ldots,i_k<H$, permitting repeated offsets. On $X<n\le2X$, select pairwise distinct primes $p_l\mid n-i_l$. Put $\alpha_l=\log p_l/\log X$. Restrict the exponent tuple to any bounded Jordan-measurable region in $[a,b]^k$ with $0<a<b<1$ and $\sum_l\alpha_l\le1$ (equivalently $P=\prod p_l\le X$). In each band $1/(j_l+1)<\alpha_l<1/j_l$ define the vector
$$V_l=(\{(n-i_l)/p_l^r\})_{2\le r\le j_l}.$$
A band with $j_l=1$ has an empty vector. Normalize the counting measure on $(n,p_1,\ldots,p_k)$ by $1/X$. On each band the limiting joint measure of exponents and vectors is
$$\prod_l(d\alpha_l/\alpha_l)\ \times\ \prod_l dV_l,$$
where each $dV_l$ is uniform probability measure on its torus. This applies to marked boxes with boundary of Haar measure zero and to any piecewise continuous exponent weight.

**Proof.** The Chinese remainder theorem gives one progression of endpoints modulo $P$ with $M=X/P+O(1)$ terms. Throughout $P\le X$ its contribution to the normalized counting measure is at most $2/P$. The independent harmonic prime measures converge by Mertens to $d\alpha_l/\alpha_l$. Repeated primes in this product measure have total weight $o(1)$ because their reciprocals squared have vanishing sum. These facts allow us to discard arbitrarily thin strips about the simplex boundary, reciprocal endpoints and finitely many hyperplanes below. After trimming $M\gg X^\epsilon$ and $X/p_l^{j_l}\gg X^\epsilon$. The zero joint Fourier mode simply counts progressions with relative error $O(X^{-\epsilon})$.

Fix a nonzero joint integer frequency $(u_{lr})$. Along the CRT progression the phase has increment
$$\theta=P\sum_{l,r} u_{lr}p_l^{-r}.$$
Each active site's least $r$ with $u_{lr}\ne0$ is denoted $r_l$. Delete small neighborhoods of the hyperplanes $S=r_l\alpha_l$ and $r_l\alpha_l=r_m\alpha_m$ for active sites $l\ne m$, where $S=\sum\alpha_l$. These are proper hyperplanes; for $k=1$ the first is $(1-r_l)\alpha_l=0$. The size of the active site's phase term is comparable to $X^{S-r_l\alpha_l}$. If all are small, one dominates, from the ordering of $r_l\alpha_l$. Hence $\|\theta\|\asymp |\theta|$ and $M\|\theta\|\asymp X/p_l^{r_l}\gg X^\epsilon$ for its leading site. The geometric-sum bound is power-saving compared with $M$.

Otherwise some active site's term has size $\gg X^\epsilon$. Fix all other primes and let $x=p_l$ vary over a dyadic interval $Y<x\le2Y$ containing such a prime. With $P'=\prod_{m\ne l}p_m$ the increment equals
$$f(x)=c x+P'\sum_{r\ge r_l}u_{lr}x^{1-r},$$
where $c$ is constant. For any fixed integer $d\ge3$ and for all $x$ in the full dyadic interval the $d$-th derivative has constant sign for sufficiently large $X$ and size comparable to $T/Y^d$, $T=P'Y^{1-r_l}$. Differentiating the least active power gives this scale, and higher terms have relative size $O_{u,d}(1/Y)$. Since the interval meets the large-term compact range, $X^\epsilon\ll T\ll X$ and $Y\gg X^a$. Choose $d>3/a$ and a sufficiently small $\eta>0$. For each $1\le h\le X^\eta$ apply the higher derivative estimate of Arias de Reyna, equation (2), to $hf$ or $-hf$. With $\lambda\asymp\Lambda\asymp hT/Y^d$ its three controlling quantities before their fixed positive powers are respectively $O(1/Y)$, $O(hT/Y^d)$ and $O(1/(hT))$. Each is power-saving uniformly in $h$, $Y$ and the other primes. Erdős–Turán discrepancy now shows that the number of **integers** in the dyadic interval satisfying $\|f(x)\|\le X^{-\eta'}$ is $O(YX^{-\delta})$ for sufficiently small fixed $\eta',\delta>0$. In particular this bounds the subset of primes we omit. Summing $1/p_l$ on these exceptions loses only $O(\log X)$ dyadic intervals. The other prime harmonic masses are bounded. Taking the union over the finitely many choices of the large site leaves a set of exponent tuples of negligible total $1/P$ mass. [Arias de Reyna, equation (2)](https://arxiv.org/html/2407.02094v1)

On the remaining tuples $M\gg X^\epsilon$ and $\|\theta\|>X^{-\eta'}$, so geometric summation saves a power on choosing $\eta'<\epsilon$. This proves the assertion for trigonometric modes on the torus and arbitrary bounded weights on the trimmed exponent sets. Approximation of the desired boxes and passage to zero-width trims proves the result. At no stage is a large-sieve conjecture or an estimate for exponential sums over primes required.

## The actual local test and the bottom tail

On a trimmed band the integer $p$ exceeds $2H$ and divides a unique window term $m=n-i$. Its valuations at $B(n)$ and $B(m)$ coincide. Indeed at every $p^r$, the residues of $m$ and $2m$ are multiples of $p$, so adding $i$ and $2i$ crosses no $p^r$-multiple and all the floors in Legendre's formula are unchanged. The first level in that formula contributes no carry, the levels $2,\ldots,j$ contribute their indicators $\mathbf1_{\{m/p^r\}\ge1/2}$, and the later levels contribute none since $p^{j+1}>4X$ eventually. Except when $p^2\mid m$, failure of the first-power window is precisely the mark of lying in the lower half at every coordinate. Thus its limiting local probability is
$$w(\alpha)=2^{1-\lfloor1/\alpha\rfloor},\qquad
\mu_H(t)=H\int_0^t w(\alpha)\frac{d\alpha}{\alpha}.$$
The probability that any $p\ge X^a$ divides a window term to at least exponent two is $O_H(X^{-a}+X^{-1/2})$. The exponent strips dropped in a first-moment estimate cost arbitrarily little by their harmonic mass. All these assertions persist on replacing the upper cutoff $X^b$ by $n^b$ since its exponent changes by $O(1/\log X)$.

For completeness, the lower tail of the actual full-multiplicity deficit is negligible as $a\downarrow0$. Fix $Y>2H$. At each fixed prime $p\le Y$ the demand $v_p(W_H(n))$ is tight, since the probability some one of the fixed $H$ terms is divisible by $p^K$ is $O_H(p^{-K})+o(1)$ as $X\to\infty$. The number of available carries at $B(n)$ diverges in probability: the lowest fixed $J$ digits are asymptotically uniform and each digit at least $p/2$ forces a carry, so its binomial lower bound diverges as $J\to\infty$, including $p=2$. At $Y<p\le X^a$ any occurrence of $p^2\mid n-i$ costs $O_H(1/Y+X^{-1/2})$ in total. For the remaining simple occurrences the complete-digit estimate in the companion paper gives probability $O_H(\sum_{j\ge1/a-O(1)}(j+1)(2/3)^j)+o(1)$ of any bad prime. Let $Y\to\infty$ and then $a\downarrow0$. We apply the multiple-prime moment and sieve arguments at fixed $a>0$ before subtracting this small first-moment error. [Complete-digit estimate](../deficit/MarkedPrimes.md)

## Eighteen consecutive shifts

Let $Z$ count bad primes among the 18 shifts in $X^a<p\le X^{8/25}$ using their one-occurrence marks. The first three factorial moments tend to $\lambda_a^k$, $k=1,2,3$, where $\lambda_a=\mu_{18}(8/25)-\mu_{18}(a)$. Indeed $3(8/25)<1$, and every ordered distinct-prime tuple is covered by the simplex. Each label may be assigned to any of 18 sites, uniquely when it occurs. For an integer $z\ge0$ we have
$$12\mathbf1_{z=0}\ge-(z-1)(z-3)(z-4)=12-12z+5z(z-1)-z(z-1)(z-2).$$
Taking expectations, subtracting the square and small-prime errors and passing to $a\downarrow0$ bounds the lower density by $(2-\lambda)(\lambda^2-3\lambda+6)/12$ from below, with $\lambda=\mu_{18}(8/25)$. The certified interval $1.972487024870131\le\lambda\le1.972487024870142$ gives the second claimed constant. A decomposition of $[1,x]$ into successive dyadic intervals transfers every dyadic lower density bound in this paper to ordinary lower natural density.

## Four consecutive shifts, including the square-root boundary

Write $S$ for the ordered finite set of bad primes among four shifts with $X^a<p\le X^{.503}$. For any prescribed subset $C$ of its decreasing pairs,
$$\mathbf1_{S=\varnothing}\ge1-\# S+\sum_{(p,q)\in C}\big(1-\#\{r\in S:r<q\}\big).$$
Indeed the exact identity with every decreasing pair and the nonnegative pair summand $\mathbf1_{\{r\in S:r<q\}=\varnothing}$ counts exactly $\#S-1$ copies of the minimum when $S$ is nonempty. Removing some pairs and replacing the summand with the first Bonferroni lower bound proves the inequality. This is a truncated inclusion–exclusion identity of Buchstab type.

Use the pairs satisfying $p\le X^{1/2}$ and $\log_X p+2\log_X q\le1$. Every triple $r<q<p$ in the resulting negative term has product $pqr\le X$. Thus the simplex theorem supplies all pair and triple limits. After $a\downarrow0$, the integral of the negative triple term at fixed $q$ contributes exactly the cumulative intensity $\mu_4(\log_X q)$; the pair itself contributes one. The result is the lower bound
$$1-\mu_4(.503)+\int_0^{1/3}(1-\mu_4(t))\big(\mu_4(\min(1/2,1-2t))-\mu_4(t)\big)\,d\mu_4(t).$$
There is no diagonal factor in this expression since the three exponents are integrated in decreasing order. The finite lower cutoff was removed by first-moment error and dominated convergence of the integrals.

The standard-library verifier bounds the integral on 200 intervals of length $1/600$. The integrand is nonnegative and decreasing because $\mu_4(1/3)<1$ and the upper cap is nonincreasing. Each mass is enclosed by summing the exact rational atanh series for individual band logarithms through exponent 39, bounding each positive remainder geometrically, and adding an explicit tail for bands $j>50$. Lower endpoints use outward rounding to $10^{-15}$. Run `python3 certify.py` to reproduce the audit, including the independent rational enclosure at eighteen shifts.

Finally if $p>n^{.503}$ divides $W_4(n)$, then $p^2>2n$ and $p>8$ eventually. Hence it divides a unique term to exponent one and its two nonzero candidates in Legendre's formula give no carry. The exact all-$H$ version is kernel-checked in the deficit companion. [Large prime obstruction](../deficit/Deficit.lean)

The two integer inequalities are checked by Lean in `SieveBounds.lean`, including arbitrary selected decreasing pairs. The Lean proof uses the existing formal-conjectures Mathlib environment. Both declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The limiting equidistribution and sieve integrals are proved in the mathematical text above.
