# Moment bounds for the full number of deficient prime bases

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Let $B(m)=\binom{2m}{m}$ and let $C_A(m)$ count the primes $p\mid m$ such that $A v_p(m)>v_p(B(m))$, for a fixed positive integer $A$. On $X<m\le2X$ let $C_{A,\le a}$ count those with $p\le (2X)^a$. For every finite $r\ge1$,
$$\lim_{a\downarrow0}\limsup_{X\to\infty}\|C_{A,\le a}\|_{L^r}=0.$$
Moreover, for every $0<c<\log 2$, $\sup_{X\ge2}\mathbb E\exp(c C_A)<\infty$. Both conclusions hold on any fixed positive-density residue class, using the corresponding conditional measure. Translating the dyadic interval by any fixed amount also preserves the assertions.

## Digit blocks with uniform bounds down to fixed primes

Set $D=\log(2X)$ and $j(p)=\lfloor D/\log p\rfloor$. For an odd prime $p$, a base-$p$ digit greater than or equal to $(p+1)/2$ forces an outgoing carry on doubling. The weak-digit fraction is $q_p=(p+1)/(2p)$. At $p=2$ the weak-digit fraction is $1/2$. For $p\mid m$ write $m=pu$ and inspect the lowest $J=j(p)-1$ digits of $u$. Their number of forced carries is a lower bound for $v_p(B(m))$. Counting all $u\le2X/p$ in complete blocks of $p^J$ and one remainder of size at most a complete block gives, whenever $q_p\le q<1$,
$$\frac1X\#\{m\le2X:p\mid m,\ v_p(B(m))<A\}\ll_{A,q}\frac{(1+j(p))^{A-1}q^{j(p)}}p.$$
Indeed $p^J\le2X/p$, and a whole block has a binomial law. This bounds all deficient simple occurrences ($v_p(m)=1$). In each band $j(p)=j\ge1$ we have $\sum 1/p\ll1$ uniformly in $j,X$. To see this write $y=(2X)^{1/(j+1)}$. If $y\ge2$, the band is contained in $(y,y^2]$, where partial summation of the Chebyshev bound gives an absolute bound for the prime reciprocal sum. When $y<2$ the band lies below 4. This estimate includes $j$ of order $\log X$.

Let $S$ count all deficient simple bases. After removing $p\le Y$, if the remaining count is at least $k$, at least one participating prime is at most $(2X)^{1/k}$ because their product divides $m$. For $Y\ge3$ take $q=(1+1/Y)/2$. The uniform digit and harmonic estimates prove
$$\Pr(S\ge\pi(Y)+k)\ll_{A,q}\sum_{j\ge k}(1+j)^{A-1}q^j.$$
Given any $c<\log2$, choose $Y$ with $qe^c<1$. Summing this tail gives $\sup_X\mathbb E e^{cS}<\infty$. Also, without removing fixed primes, setting $q=2/3$ bounds the probability of a deficient simple base $p\le(2X)^a$ by $O_A(\sum_{j\ge\lfloor1/a\rfloor}(1+j)^{A-1}(2/3)^j)$. This tends to zero.

## Repeated prime bases

Let $R_Y(m)=\#\{p>Y:p^2\mid m\}$. For every $s>0$ expansion of the nonnegative squarefree divisor product and counting over $m\le2X$ give
$$\mathbb E(e^{sR_Y}-1)\le 2\bigg(\prod_{p>Y}\left(1+\frac{e^s-1}{p^2}\right)-1\bigg)\ll_s 1/Y\qquad(Y\ge2).$$
The estimate uses $\lfloor2X/d^2\rfloor/X\le2/d^2$ and is uniform in $X$. The bound for all repeated bases follows by including $p=2$. For any fixed prime $p$, $v_p(m)$ is tight because $\Pr(v_p(m)\ge K)\le 2p^{-K}$. Meanwhile $v_p(B(m))$ diverges in probability, by the forced carries in any fixed number of asymptotically uniform low digits of $m$. Thus the probability that any of the finitely many $p\le Y$ is deficient tends to zero. Taking $Y\to\infty$ shows that the probability of any deficient repeated prime tends to zero.

Hölder applied to $C_A\le S+R_0$ gives the asserted exponential bound, taking a Hölder exponent strictly above 1 with $c$ times that exponent still below $\log2$. The preceding two sections give the vanishing small-deficit probability. By Cauchy–Schwarz, $\mathbb E C_{A,\le a}^{r}\le (\mathbb E C_A^{2r})^{1/2}\Pr(C_{A,\le a}>0)^{1/2}$, proving the moment exhaustion. Conditioning on a fixed residue class multiplies nonnegative dyadic means by at most a fixed factor for large $X$. For a translated dyad use the same proof with the counting upper bound $2X+O(1)$.

## Raw adjacent mixed moments

Write $w_A(\alpha)=\Pr(\mathrm{Bin}(\lfloor1/\alpha\rfloor-1,1/2)<A)$ and $\lambda_A=\int_0^1w_A(\alpha)\,d\alpha/\alpha$. For consecutive rows and any fixed positive integers $A,B$,
$$\lim_{X\to\infty}\frac1X\sum_{X<n\le2X} C_A(n)C_B(n-1)=\lambda_A\lambda_B.$$
For fixed positive cutoff, the two marked medium counts factor by the two-prime simplex. A medium mark against an opposite giant factors by the centered Kátai theorem, and the product of the two unmarked giant indicators factors by the joint consecutive-bin law. These arguments permit each row to have its own power. An exponent strip at a reciprocal boundary has negligible first moment of occurrences and bounded count above a fixed cutoff, so it can be restored in every finite moment. Deficient repeated bases have vanishing $L^r$ norm by the same exponential bound and probability estimate. Restore the lower cutoff by Cauchy–Schwarz and the $L^2$ exhaustion just proved. Dyadic summation gives the corresponding ordinary Cesàro limit. The same argument works for $n=ht$, $n-h=h(t-1)$ when averaged in $t$, since the truncated mixed calculation applies to these scaled consecutive rows as shown in the linked proof. The tail estimate on fixed classes by itself does not supply the truncated joint unmarked law on arbitrary progressions. [Conditional marked moments](Katai.md) [Full single-site law and fixed-multiple transfer](SmallRemainder.md)

For example set $V_A=\lambda_A+\iint_{\alpha+\beta\le1}w_A(\alpha)w_A(\beta)\,d\alpha\,d\beta/(\alpha\beta)-\lambda_A^2$. The complete deficient-base count of $[n(n-1)]^A$ against $B(n)$ has limiting variance $2V_A$. Indeed its difference from $C_A(n)+C_A(n-1)$ is supported on the finitely many exceptional transfer primes and tends to zero in $L^2$. The diagonal one-row mixed factorial moment is the same-row simplex integral, now with full moment exhaustion. More generally every one-row ordinary polynomial moment agrees with its independent-mark Poisson–Dirichlet model. Both conclusions concern the actual counts and their full prime-power demands. [Local valuation transfer](README.md) [Single-row prime-factor carry law](https://arxiv.org/abs/1909.03903)
