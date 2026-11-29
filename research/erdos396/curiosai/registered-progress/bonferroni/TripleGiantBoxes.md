# Third-order upper bounds for prime-size boxes on a fixed progression

Fix an integer $M>3$, let $X=MT$, and take $v_i(t)=Mt-i$, $1\le i\le3$, $1\le t\le T$. Let $I_i=[\alpha_i,\beta_i]\subseteq[1/2,1]$, and suppose $\sum_i\alpha_i\ge2+\eta$, $\eta>0$. With an absolute implied constant,
$$
 \limsup_{T\to\infty}\frac1T\#\{t:\log P^+(v_i(t))/\log X\in I_i\ (1\le i\le3)\}
 \ll \eta^{-3}\prod_{i=1}^3 (\beta_i-\alpha_i).
 \tag{1}
$$
For any fixed $M$ the limit superior is over every scale. The implied constant is independent of $M$. For $v_i=1$ take $P^+(1)=1$. The estimate also bounds the contribution from the no-carry giant primes in the third factorial moment for $h=3,D=2$. An equality case $p=\sqrt X$ can include only $O_M(1/\sqrt X)$ of the progression.

The idea of applying a three-dimensional upper-bound sieve after switching to complementary cofactors appears in Proposition 3.1 of Zhiyuan Yang's October 2026 preprint, for a central prime near exponent one and two comparable outer primes. That proposition states a near-diagonal bound on unrestricted integers. The argument below gives the rectangular bound and checks all factors from conditioning on the original residue class. [Yang, Proposition 3.1](https://arxiv.org/html/2610.23280v1#S3)

## Cofactors and roots

First count triples with $a_i=v_i/P^+(v_i)$ in bands $X^{u_i}\le a_i\le X^{w_i}$, $0\le u_i\le w_i$, $\sum_i w_i\le1-\eta$, and all three prime quotients at least $\sqrt X$. The divisibility conditions $a_i\mid Mt-i$ either are incompatible or define one residue class modulo $Q=\operatorname{lcm}_{i}(a_i/(M,a_i))$. For any compatible tuple, $(M,a_i)\mid i$ and $(a_i,a_j)\mid i-j$. Consequently
$$
 Q\ge \frac{a_1a_2a_3}{12}.
$$
Indeed the product of the three $(M,a_i)$ is at most $1\cdot2\cdot3=6$, and only the pair $(1,3)$ can have a gcd exceeding one, by a factor at most two. Put $M'=\prod_{p\mid M,\ p\ge5}p$. Every eligible $a_i$ is coprime to $M'$.

Write $t=t_0+Qv$ over an interval of length $T/Q$ (up to a discrepancy of one in the count). Then $F_i(v)=(M(t_0+Qv)-i)/a_i$ is integer affine. For every prime $\ell\ge5$ not dividing $M a_1a_2a_3$, the three divisibility conditions $\ell\mid F_i(v)$ select exactly three distinct residue classes modulo $\ell$, since $MQ$ is invertible and the offsets differ by 1 or 2. Put $R=X^{\eta/4}$, $z=R^{1/16}$, and $P=\prod_{5\le\ell\le z,\ \ell\nmid M a_1a_2a_3}\ell$. A triple of primes at least $\sqrt X$ avoids these forbidden roots.

## The upper-bound sieve and its errors

For squarefree $d\mid P$, let $g(d)=3^{\omega(d)}/d$ and $h(d)=\prod_{\ell\mid d}3/(\ell-3)$. The count for the union of the forbidden roots at every $\ell\mid d$ is $(T/Q)g(d)+O(3^{\omega(d)})$ by the Chinese remainder theorem. With the Selberg weights supported on $d\mid P$, $d\le R$, the upper bound for each tuple is
$$
 \frac{T/Q}{G(R)}+O\big(R^2(1+\log R)^4\big),
 \qquad G(R)=\sum_{d\le R,\ d\mid P}h(d).
 \tag{2}
$$
For completeness, put $y_k=\mu(k)h(k)/G(R)$ on the same support and zero off it. Define $\lambda_d$ by $\sum_{k\mid d}\lambda_dg(d)=y_k$, where the sum is over multiples $d$ of the fixed $k$. Inversion gives $\lambda_1=1$ and
$$
 |\lambda_d|=
 \frac{\prod_{\ell\mid d}(1+h(\ell))}{G(R)}
 \sum_{m\le R/d,\ m\mid P,\ (m,d)=1}h(m)\le1.
$$
The numerator enumerates distinct eligible $em\le R$ with $e\mid d$. Expanding the usual square $(\sum_{d\mid P,\,d\mid F_1 F_2 F_3}\lambda_d)^2$ majorizes the indicator of survival. The main quadratic form is
$\sum_{d,e}\lambda_d\lambda_e g([d,e])=\sum_k y_k^2/h(k)=1/G(R)$ by expanding $1/g((d,e))=\sum_{k\mid(d,e)}1/h(k)$. The total error is at most a constant times $(\sum_{d\le R}3^{\omega(d)})^2\le R^2(1+\log R)^4$, by the ternary divisor bound.

Give each divisor $d\mid P$ probability proportional to $h(d)$. The expected value of $\log d$ is $\sum_{\ell\mid P}3\log\ell/\ell\le(3/16+o(1))\log R$ by Mertens' theorem. Markov's inequality gives
$$
 \frac1{G(R)}\le 2\prod_{\ell\mid P}(1-3/\ell)
 \ll \frac{B(M')}{(\log R)^3}\prod_{i=1}^3 f(a_i),
 \quad B(M')=\prod_{p\mid M'}(1-3/p)^{-1},
 \quad f(a)=\prod_{p\mid a,\ p\ge5}(1+8/p).
$$
Here $\prod_{5\le p\le z}(1-3/p)\ll (\log z)^{-3}$, and $(1-3/p)^{-1}\le1+8/p$ for $p\ge5$. At most $X^{1-\eta}$ cofactor triples occur. The errors from (2), summed and divided by $T$, are $O(M X^{-\eta/2}(1+\log X)^4)=o(1)$ for fixed $M,\eta$.

## The original progression's local factors

For each fixed $M'$ and any fixed band $0\le u\le w$,
$$
 \limsup_{X\to\infty}\frac1{\log X}
 \sum_{X^u\le a\le X^w,\ (a,M')=1}\frac{f(a)}a
 \le C (w-u)\frac{\varphi(M')}{M'}
$$
with absolute $C$. Expand $f(a)=\sum_{d\mid a}c(d)$ with nonnegative $c(d)$, $c(p)=8/p$ at primes $p\ge5$, $c(p)=0$ otherwise and $c(p^j)=0$ for $j\ge2$, multiplicatively. Then $\sum c(d)/d\le\prod_p(1+8/p^2)<\infty$. For each fixed $d$ coprime to $M'$, the harmonic sum over $m=a/d$ coprime to $M'$ divided by $\log X$ tends to $(w-u)\varphi(M')/M'$, using inclusion-exclusion in the fixed modulus. Without the coprimality it is at most $(w-u)\log X+2$, uniformly in $d$. Dominated convergence proves the bound, including zero-width and zero-lower-endpoint cases.

The residual factor from $M'$ is bounded by the absolute constant
$$
 B(M')\big(\varphi(M')/M'\big)^3
 \le\prod_{p\ge5}\frac{(1-1/p)^3}{1-3/p}<\infty.
$$
Summing (2) now gives the asserted cofactor box upper bound $\ll\eta^{-3}\prod_i(w_i-u_i)$. For prime exponent boxes discard $t<TX^{-\gamma}$ for fixed $\gamma>0$, of normalized size $o(1)$. For the remaining $t$ and large $X$, the cofactor exponents lie between $u_i=\max(0,1-\beta_i-2\gamma)$ and $w_i=1-\alpha_i$. The upper endpoints still have sum at most $1-\eta$. Send $\gamma\downarrow0$ to obtain (1).

## Consequences and extent

Every subsequential joint distribution of the three largest-prime exponents is locally absolutely continuous on the open part of $[1/2,1]^3$ with $\alpha_1+\alpha_2+\alpha_3>2$. Indeed, apply (1) first to boxes compactly within the region, enlarging to open boxes to transfer the estimate to the limiting measure, then use countable coverings. The density there is $O((\alpha_1+\alpha_2+\alpha_3-2)^{-3})$ almost everywhere, uniformly in $M$. The region occupies $5/6$ of the exponent cube's Lebesgue volume, by scaling to the unit cube and removing the simplex where the three coordinates sum to at most one. For $0<\delta\le1/6$, the probability that all three primes exceed $X^{1-\delta}$ is $O(\delta^3)$, as compared with the $O(\delta^2)$ obtainable from two rows.

The implicit constant in (1) gives no sharp comparison with the independent reference density $1/(\alpha_1\alpha_2\alpha_3)$. The complementary region at exponent sum at most two can have positive independent probability. The signed endpoint comparison therefore remains open in this argument.
