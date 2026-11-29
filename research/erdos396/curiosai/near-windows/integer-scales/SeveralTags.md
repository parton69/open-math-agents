# Two small marked factors and a smooth observation at any shifted integer

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

On an ordinary dyad let the distinguished integer be $m$, and tag a fixed ordered tuple of distinct positive-exponent primes on any prescribed finite list of rows $m+d$. The integers $d$ are fixed. The combined exponent of the tags at $d=0$ is bounded by $b$, and the combined exponent elsewhere by $s$, with $b+2s\le1$. For a fixed $t>1$, adjoin the indicator that the distinguished integer is $X^{1/t}$-smooth. Then the joint expectation of the tagged-size and tagged-carry tests times this indicator agrees with the model with independent Poisson–Dirichlet size profiles at distinct rows and independent Haar digit coordinates at each selected prime. This statement specifies tagged factorial moments and permits multiple tags at one row. In particular any two tags of exponent at most $1/4$ can be observed against a giant at any row, including their own, by complementing the smoothness test at $t=2$. Diagonal coincidences at the same site amount to a single tag with the product of its digit tests. At a fixed nonzero shift a prime dividing both rows divides their difference and disappears above the lower cutoff.

## The part that uses smooth numbers in arithmetic progressions

First fix a lower exponent $a>0$, bound the number of slots by $k$, and stay a positive distance from the budget boundary. Replace all digit tests by their Haar means. Denote the product of the distinguished-row tags by $P_0$, the product of all remaining tags by $P_1$, and the empty product by $1$. Tags at the distinguished row exceeding $X^{1/t}$ make the smooth term zero. Otherwise set $m=P_0u$. For each other tag $p$ at shift $d$, one obtains $u\equiv -d P_0^{-1}\pmod p$. It is a reduced class since $p>X^a$ eventually exceeds every nonzero shift and the tags are distinct. Chinese remaindering produces one reduced class modulo $P_1$.

Write $U=CX/P_0$ at either dyadic endpoint, where $C=1$ or $2$, and $y=X^{1/t}$. If $y\ge U$, all integers to $U$ are smooth and a direct class count gives $U/P_1+O(1)$. When $y<U$, $y$ is bounded below by a fixed positive power of $U$, and $U$ by a fixed power of $X$ whenever off-site tags are present. A uniform compact-range Dickman estimate gives $\Psi(U,y)\asymp_{t}U$. Interior trimming gives $P_1\le U^{1/2-\eta}$ with some fixed $\eta>0$. The second, possibly ineffective estimate in Harper's Theorem 1 therefore yields

$$
\sum_{q\le U^{1/2-\eta}}\max_{(r,q)=1}
\left|\Psi(U,y;q,r)-\frac{\Psi_q(U,y)}{\varphi(q)}\right|=o(U)
$$

uniformly as $P_0$ varies on these boxes. Indeed its three terms are bounded by $O_A(U/\log^A U)$, $O(Uy^{-c})$, and $O(U^{1-\eta}\log^{7/2}U)$. One applies the theorem twice at the actual endpoints, so no maximum over the endpoint is required. For $y\ge U$ the elementary error summed over moduli is $O(U^{1/2-\eta})$. If there are no off-site tags, use the ordinary one-row law directly. [A. J. Harper, Theorem 1, pp. 3–4](https://arxiv.org/pdf/1208.5992)

For each fixed labelled $P_0$ tuple, a modulus $P_1$ has at most $k!$ labelled representations on the selected rows. Bounded exponent weights can be included in the absolute error. The sum of the preceding $o(U)$ over distinguished tuples is $o(X)$ because $\sum_{\text{tuples}}1/P_0=O_{a,k}(1)$. For each $P_1$, excluding integers divisible by its prime factors changes $\Psi(U,y)$ by $O_k(UX^{-a})$, while $P_1/\varphi(P_1)=1+O_k(X^{-a})$. Consequently replacing the principal term with $\Psi(U,y)/P_1$ costs $o(X)$ after summing the harmonic weights at both sites.

The compact Dickman asymptotic now gives harmonic tuple measure $\prod_i d\alpha_i/\alpha_i$, multiplied in the smooth term by

$$
\mathbf1_{\max_{i\text{ at }0}\alpha_i\le1/t}\,
\rho\!\left(t\left(1-\sum_{i\text{ at }0}\alpha_i\right)\right).
$$

This is the one-site tagged-size Palm law at the distinguished integer. The other tagged rows retain harmonic measure on their own simplex. Their total is already at most $s\le1/2$, so the individual simplex cuts are automatic. At $t=2$ and distinguished tags of total at most $1/2$, the giant factor on complementing equals $\log(2(1-\sum_{i\text{ at }0}\alpha_i))$. When $P_1=1$ or $P_0=1$, the same formula uses the corresponding empty product. [Classical compact Dickman limits](https://www.numdam.org/item/JTNB_1993__5_2_411_0.pdf)

## Nonconstant digit modes

For a trigonometric monomial at the selected digits, write $m=P_0u$, keeping the distinguished tuple labelled. The multiplicative smooth test separates into its factors at $P_0$ and $u$. Apply the peeled Kátai argument to $u$. For distinct dilation primes $r,l$ the variable on the off-diagonal is $z=P_0v$. At the distinguished tuple the two sets of phases are $rV_i(z)$ and $lV_i(z)$. Every off-site tuple is on forms $rz+d$ or $lz+d'$ with nonzero intercepts. Use dilation primes larger than the absolute values of all nonzero shifts. For $r\ne l$ the determinant $r d'-l d$ cannot vanish because it would force $r\mid d$. Equal slopes and unequal intercepts differ by a nonzero fixed integer. Every large tag on a nonzero-intercept form is also coprime to $P_0$. Thus all selected bases are distinct apart from the intentionally shared distinguished tuple and exact same-row coincidences already combined.

Their total exponent is at most $b+2s$. The affine CRT simplex supplies independent torus coordinates at the distinct bases. If any nonzero-intercept frequency is nonzero, its Haar integral vanishes. Otherwise a nonzero frequency on the shared distinguished tuple becomes $(r-l)k\ne0$. The diagonal and outer averaging over labelled $P_0$ use $\sum1/P_0=O(1)$ exactly as in the peeled proof. The completely multiplicative test may depend on $X$. The argument is immediate from the ordinary single-site marked law if every tag lies on the distinguished row. After continuous approximation of digit boxes, errors are bounded by their Haar boundary masses using the original tagged counts, which are uniformly bounded at positive lower cutoff. [Peeled Kátai proof](../PeeledKatai.md) [Detailed off-diagonal audit](PeeledAudit.md) [Affine marked simplex](../../medium-sieve/README.md)

Discarding tuples in an arbitrarily narrow strip at a reciprocal, smooth, or budget boundary costs $o(1)$ as the strip width tends to zero. Dominate by the unconditioned unmarked tuple count, and use the ordinary affine simplex and the absolute continuity of its harmonic measure. The dyadic scaling and finitely many fixed additive shifts do not affect this argument. This proves the claimed mixed law on the closed budget, with each positive lower cutoff fixed before taking the scale limit.

## Cumulants used in the quadratic weight

Let $M$ be the Bernoulli failure mark of a prime of size $x$, with mean $w(x)$, and let $F_x$ be any bounded real function of that mark and its size, supported in a compact part of $(0,1/4]$. Put $f(x)=\mathbb E F_x$, $d\pi(x)=dx/x$, $C=\sum M$, and $T=\sum F_x-\int f\,d\pi$ on a single row. Then

$$
\begin{aligned}
\operatorname{Var}(T)&=\int\mathbb E F_x^2\,d\pi(x),\\
\operatorname{Cov}(C,T)&=\int\mathbb E[F_x(M+\log(1-x))]\,d\pi(x),\\
\operatorname{Cov}(C,T^2)&=\int\mathbb E[F_x^2(M+\log(1-x))]\,d\pi(x)\\
&\quad+\iint f(x)f(y)\log\!\left(\frac{1-x-y}{(1-x)(1-y)}\right)\,d\pi(x)d\pi(y).
\end{aligned}
$$

To obtain the last identity expand $\operatorname{cum}(C,\sum F,\sum F)$ by coincident prime bases. When all bases coincide the contribution is $\int\mathbb E(MF_x^2)$. Coincident $F$ tags and a distinct $C$ tag give $\int\mathbb EF_x^2\log(1-x)$ after centering. A $C$ tag coinciding with just one of the $F$ tags contributes zero after centering because $x+y\le1/2$. For all distinct bases the missing $C$-tag intensity above $1-x-y$ is $-\log(1-x-y)$, since that range consists of giants. Subtracting the two centered first-order corrections gives the stated logarithmic kernel. The same expansions give the first two identities. For sums over $H$ fixed shifts all three right-hand sides are multiplied by $H$. The prime simplex handles a distinguished medium tag, since the total budget is at most $1/2+1/4+1/4=1$. The mixed smooth-observation result above handles its unmarked giant. The resulting mixed factorial moments are those of independent rows, so the mixed cumulants from different rows vanish. The full one-row count can be restored by uniform moment exhaustion. [Moment exhaustion](../MomentTails.md)
