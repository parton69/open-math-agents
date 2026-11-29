# A square weight for 133 shifted central-binomial divisibility tests

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Write $B(n)=\binom{2n}{n}$. Fix any 133 distinct nonnegative offsets $h_i$. On a set of lower ordinary natural density greater than $5.50\cdot10^{-9}$ the integer
$$
R(n)=\frac{\prod_i(n-h_i)}{\gcd(\prod_i(n-h_i),B(n))}
$$
is squarefree and has at most 132 prime divisors. In particular the offsets can be $0,\ldots,132$. For 18 consecutive factors the same method gives lower density greater than $0.00024207$ with at most 17 missing primes. The earlier two-site and adjacent count certificates give complementary bounds at short lengths. [Adjacent and nine-factor certificates](../profile-bound/README.md)

## The centered carry count

Use $X<n\le 2X$ and write $C_i$ for the number of distinct deficient prime bases of $n-h_i$ at its own binomial coefficient. At a positive normalized exponent $x=\log p/\log X$ the deficiency mark $M_p$ for a simple prime has Haar mean $w(x)=2^{1-\lfloor1/x\rfloor}$. Above $x=1/2$ it is one away from a vanishing transition band. Endpoint conventions at reciprocal edges have zero effect. The mean of each $C_i$ is $\lambda=\int_0^1 w(x)\,dx/x$. One-site marked factorial intensities for distinct primes are the product of the harmonic prime-size and Haar digit measures on the simplex of exponent sum less than one. The analogous affine theorem holds across fixed shifts with combined exponent sum less than one. [Ford and Konyagin](https://arxiv.org/abs/1909.03903) [Affine marked simplex and prime-power estimates](../../medium-sieve/README.md) [Full first-moment exhaustion](../MomentTails.md)

Set $I=(1/20,1/4]$, $S=\sum_i C_i$ and
$$T=\sum_i\sum_{p\mid n-h_i,\,x\in I}(M_p-w(x)).$$
The fixed lower cutoff bounds $T$ uniformly. Put
$$v=\int_I w(1-w)\frac{dx}{x},\qquad
k=\int_I w(1-w)\{1-w+\log(1-x)\}\frac{dx}{x}.$$
For any fixed set of $H$ offsets the ordinary dyadic limits are
$$
ET=0,\quad ET^2=Hv,\quad ES=H\lambda,\quad E(ST)=Hv,\quad
E(ST^2)=H^2\lambda v+Hk. \tag{1}
$$
Here and below an equality for $E$ denotes its stated limiting mean. The unbounded tiny-prime part of $S$ can be removed in any of these formulas by its vanishing first-moment tail times the fixed bound for $1,|T|,T^2$.

For the terms of $S$ coming from primes of exponent at most $1/2$, two tags from $T$ and a third distinct prime have exponent sum at most one. The affine marked simplex annihilates terms with a solitary centered mark. The exceptions are coincident prime indices. A prime above the lower cutoff cannot divide two distinct fixed translates, so every coincidence is at one site. When the two tags coincide, the conditional second moment is $w(1-w)$. On the same site their product with the mark at that prime has conditional mean $w(1-w)^2$. For a different prime on that site the remaining exponent budget is $1-x$, giving mean $\int_0^{1-x}w(y)\,dy/y$ for all the other deficient bases, including the giant. Subtracting the unrestricted mean removes $\int_{1-x}^1dy/y=-\log(1-x)$ since $x\le1/4$. These are exactly the two terms of $k$. When a prime in $S$ equals just one of two distinct tags, the other centered mark still has integral zero.

## Terms involving a giant prime

For a fixed row $m=n-h_j$ let $G(m)$ denote the presence of a prime factor of exponent greater than $1/2$. Use $1-1_{P^+(m)\le\sqrt X}$ after removing the negligible boundary where a second such prime or a carry is possible. The smooth indicator is completely multiplicative with the cutoff fixed. We need two facts about its product with tags.

First, any tuple of one or two *distinct* tags with a centered factor at each tag has zero mean against $G(m)$. When all tags are on $m$, this is the one-row conditional digit law. In the other cases write the tagged rows as $m+c_i$. If some tags are on $m$, keep their ordered tuple $Q$ (the product of their distinct primes) fixed as part of the summation index, write $m=Qu$ and apply the divisor-averaging Cauchy–Schwarz argument in $(Q,u)$. With no such tags take $Q=1$. Resolve each centered carry test into nonzero Fourier modes in its digit vector after bounded smooth approximation. At two distinct fixed amplifier primes $r,t$, the rows for the outside tags are $rz+c_i,tz+c_i$, $z=Qu'$. For $c_i,c_j\ne0$ their common large prime would divide $r c_j-t c_i$. Taking distinct primes larger than every nonzero $|c_i|$ excludes this equality. Within one copy different offsets have a fixed nonzero difference. Every retained tag dividing $Q$ is coprime to every outside row for large $X$. Repeated slots within a single row have already been restricted to distinct primes. The total exponent of all distinct primes in the two copies is at most twice the total size of outside tags plus the total size of the shared tags, hence at most one. The affine simplex makes the outside Fourier coordinate integrate to zero. Diagonal amplifier pairs and the ordinary divisor-count replacement have the bounds in the one- and two-row proofs, since the tuple counts are bounded and $\sum_Q1/Q=O(1)$. The argument also treats one centered factor on a single tag. To recover the digit-step tests, use the single-tag or single-row marginal to bound the error of the approximations against all other bounded finite-cutoff factors. At the upper exponent boundary first trim $x<1/4-\eta$, then restore the tags using the vanishing bin-strip mass. For $(M_p-w)^2=w(1-w)+(1-2w)(M_p-w)$ only its first term survives against a giant at a different row. [Common-tuple Kátai argument](../PeeledKatai.md) [Independent check of the common prime and Fourier frequencies](../integer-scales/PeeledAudit.md)

Second, an unmarked tag at one row has its usual harmonic mean against a giant at another row, multiplied by $\log2$. Here a classical prime distribution theorem suffices. If the tag $p$ divides $m+c$, $c\ne0$, write $m=lq$ with $q>\sqrt X$ prime. Duplicates or variable threshold conventions are negligible by a square-root boundary strip, and $l\le 3\sqrt X$. Trim $p\le X^{1/4-\eta}$. For $p\nmid l$ one asks for $q\equiv-c/l\pmod p$ on an interval with upper endpoint at most $Y=3X/l$ and lower endpoint at least $\sqrt X$. The classical maximal Bombieri–Vinogradov theorem gives total error over these $p$ of $O_A(Y/(\log Y)^A)$ at each $l$, since $X^{1/4-\eta}\le\sqrt{Y}/(\log Y)^{B(A)}$. Partial summation gives the prime-count version and also allows comparison with $\pi/\varphi(p)$ on this interval. Summing over $l$ costs $O_A(X(\log X)^{1-A})$. Counting giant factors without the tag gives $\log 2+o(1)$ per integer. Changing $1/(p-1)$ to $1/p$ and omitting $l$ divisible by $p$ in the main term costs $o(X)$, by $p>X^{1/20}$ and the harmonic bound $\sum_{l\le3\sqrt X,p\mid l}1/l\ll(\log X)/p$. Bounded weights per $p$ preserve the error. Restoring the trimmed tag range costs $o_{\eta\to0}(1)$ in normalized mean. This proves the missing unmarked diagonal in (1) for every fixed nonzero shift. [Bombieri–Vinogradov, statement (1.1)](https://doi.org/10.1112/S0010437X2500747X) [Maximal form, Theorem 8](https://tigerweb.towson.edu/akumchev/a17.pdf)

## Passing to the full missing divisor

Let $a=111/40$ and take the nonnegative weight $W=(a-T)^2$. The five moments give
$$
E[(H-S)W]=H\Delta_H,\qquad
\Delta_H=2av-k-(\lambda-1)(a^2+Hv).
$$
On $S\le H-1$, one has $T\le S$ and $-T\le(5H/8)(1+o(1))$, since $w(x)/x\le5/8$ on $I$ and the logarithms of the distinct prime divisors of each row sum to at most its logarithm. For $H\ge8$ these bounds imply $W\le H^2+o(1)$ on the successful set. Its complement has $(H-S)W\le0$. Consequently the lower ordinary density of $S\le H-1$ is at least $\Delta_H/H^2$ whenever $\Delta_H>0$. The same summation over dyadic intervals applies because the resulting event is expressed using the actual $C_i$. For every fixed window the deficient bases are simple and distinct across different rows outside a zero-density exceptional set. Primes bounded in terms of the diameter have tight demands and diverging binomial supply in probability. For larger primes dividing a term, the recurrence of the central binomial coefficients identifies its valuation at that term and at $n$. This gives the claimed conclusion for $R(n)$. [Transfer to the endpoint](../README.md)

The rational calculation uses positive remainder bounds for the logarithm and the series $\int_a^b\log(1-x)\,dx/x=-\sum_{m\ge1}(b^m-a^m)/m^2$. It gives $\Delta_{133}>0.0000973297$. The finite pointwise, moment and last numerical inequalities are checked in Lean. The analytic correlation and exhaustion proofs are given above. Run `python3 certify.py` and `lake env lean SquareWeight.lean` in the pinned project. [Rational constants](certify.py) [Lean proof](SquareWeight.lean)
