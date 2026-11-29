# Fully paid extensions at all but finitely many additive shifts

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

For all but fewer than $2^{730}$ integers $h\ge2$, the set of endpoints with

$$n(n-1)(n-h)\mid\binom{2n}{n}$$

has upper logarithmic density greater than $2^{-730}$, hence upper ordinary natural density greater than $2^{-730}$. The theorem permits a finite exceptional set of third offsets, whose positions are undetermined. In particular it does not single out $h=2$. A different result for that prescribed consecutive triple gives a positive **lower** ordinary density with at most four prime obstructions, all on its third factor. [Two fully paid adjacent rows](CompleteAdjacent.md) [Prescribed-third-site result](ThirdSite.md)

More generally one can start with any arithmetic event of positive upper logarithmic density. For every fixed power $b$ it can be intersected with $(n-h)^b\mid\binom{2(n-h)}{n-h}$ at all but finitely many $h$, each with a common positive upper-density bound. Iteration gives arbitrarily long patterns, starting with the fixed adjacent pair: at each step all but finitely many offsets are available. The exceptional set and the new density bound can depend on the existing pattern and on the newly required power.

## Orthogonality of smoothness at distinct translates

For integral $v\ge2$ let $S_v(t)$ be the indicator $P^+(t)\le t^{1/v}$ and put $q=\rho(v)$. For each fixed distinct pair of integer shifts $h_1,h_2$, one has

$$
\lim_{x\to\infty}\frac1{\log x}\sum_{n\le x}
\frac{S_v(n-h_1)S_v(n-h_2)}{n}=q^2.
$$

The same limit holds on $[x/\omega(x),x]$ with normalization $\log\omega(x)$ for each $\omega(x)\to\infty$, $\omega(x)\le\log(3x)$. To check the source hypotheses fix a moving interval and use $g_x(t)=1_{P^+(t)\le x^{1/v}}$. This is real, bounded by one, and completely multiplicative. Teräväinen's Definition 1.1 is the fixed-residue-class uniformity of its ordinary mean on $[x,2x]$. His §4, equation (4.5) for zero large prime factors gives the one-site Dickman limit in every such class and in particular that uniformity. Theorem 1.4 is stated for **every fixed nonzero integer shift**; apply it to two copies of $g_x$ with shift $h_1-h_2$. Both slopes are one as required by its stated version. Translating the averaging variable by $h_1$ gives an error $o(1)$ in its normalized harmonic average. Each dyadic mean is $q+o(1)$.

The scale-dependent test at $x$ may be replaced by the local $S_v(t)$. On the moving interval $x/\log(3x)-O(1)\le t\le x+O(1)$ the two cutoffs differ by $o(1)$ in normalized exponents. More explicitly, for fixed positive $\eta<1/v$ and large $x$, any discrepancy requires a prime in $[t^{1/v-\eta},t^{1/v+\eta}]$. This fixed local strip has ordinary upper density $O_v(\eta)$ by its harmonic prime first moment on dyads, hence the same upper bound on every permitted moving harmonic average by partial summation. Sending $\eta\downarrow0$ proves the replacement. The paper also performs this substitution in (4.6)–(4.7). For global densities stack the half-open intervals $[y/\log(3y),y]$ backwards from $x$. Beyond any fixed large threshold all individual normalized errors are at most any prescribed tolerance. Their harmonic lengths add, while the final bounded segment has $o(\log x)$ mass. This is the passage noted in Remark 1.8. [J. Teräväinen, *On binary correlations of multiplicative functions*, Definition 1.1, Theorem 1.4, Remark 1.8 and §4, Forum Math. Sigma 6 (2018), e10](https://arxiv.org/pdf/1710.01195v2)

The single-site smooth indicator has ordinary mean $q$, which likewise transfers to the harmonic averages. Thus the bounded translates of $S_v-q$ are mutually orthogonal under any subsequential global logarithmic mean and have squared norm $q(1-q)$.

## A finite exceptional set by Bessel's inequality

Let $\mathcal A$ be any event of positive upper logarithmic density and choose a sequence $x_i\to\infty$ realizing a positive limiting logarithmic mass $a$ for $\mathcal A$. By diagonal subselection, all scalar products of a countable family of bounded functions can be made convergent, including the indicators of our events, their translates, and finite products. Denote the resulting positive linear mean by $\mu$. It is translation invariant, since every fixed shift perturbs a global logarithmic average by $o(1)$. The positive semidefinite scalar product $\mu(f\bar g)$ allows the usual finite Bessel inequality, either after quotienting by null functions or directly by expanding a nonnegative square. The one chosen subsequence suffices for every shift simultaneously.

For a finite set of distinct shifts $F$, apply Bessel to $1_{\mathcal A}-a$ and the centered smooth translates. One obtains

$$
\sum_{h\in F}\left|\mu(1_{\mathcal A}S_v(n-h))-aq\right|^2
\le a(1-a)q(1-q).
$$

Consequently fewer than $4/(a q)$ shifts can have $\mu(1_{\mathcal A}S_v(n-h))<a q/2$. The conclusion for the whole set of integer shifts follows by applying the same upper bound to every finite subset.

Write $G_b(t)=1_{t^b\mid B(t)}$, with $B(t)=\binom{2t}{t}$. At a smooth site the ordinary mass where this fails is at most $q e_b(v)$, where $e_b(v)\to0$ for every fixed required power $b$. For $b=1$ one may take $e_1(v)=(v+1)2^{1-v}$. This comes from summing the conditional Bernoulli failure probabilities over the prime-size profile and using the tight small-prime and repeated-prime errors. An ordinary upper bound transfers to the same global logarithmic mean. Choose $v$ so $e_b(v)\le a/4$. At each nonexceptional shift this gives

$$\mu(1_{\mathcal A}G_b(n-h))\ge a q/2-qe_b(v)\ge a q/4.$$

Every such event therefore has upper logarithmic density at least $a q/4$. For a counting function of ordinary upper density $d$, partial summation bounds its upper logarithmic density by $d$, so the same lower bound holds for its upper ordinary density. If one wishes to iterate, keep this same subsequential mean, use $\mathcal A\cap\{G_b(n-h)=1\}$ as the next event, and apply the calculation with its new positive mass. The bound for each additional exceptional set is $4/(a_{\rm old}\rho(v_{\rm new}))$, and the guaranteed next mass is $a_{\rm old}\rho(v_{\rm new})/4$, choosing $e_{b_{\rm new}}(v_{\rm new})\le a_{\rm old}/4$. This also works with any prescribed infinite candidate set for each new offset. [One-row smooth conditional losses](../SmallRemainder.md)

For the triple take $\mathcal A$ to specify that $n$ and $n-1$ are paid at their own central binomial coefficients on the smooth pair constructed in the adjacent theorem. Its ordinary lower density exceeds $\delta=2^{-78}$, so the logarithmic subsequence has $a>\delta$ if it realizes its upper logarithmic density. For $v=88$ one has $89/2^{87}\le2^{-80}=\delta/4$ and a rational lower Dickman recurrence gives $\rho(88)>2^{-650}$. The preceding estimates give fewer than $2^{730}$ exceptions and a common density strictly greater than $2^{-730}$. For each fixed past row $n-h$ Legendre's formula transfers binomial supply to $B(n)$ for $p>2h$. Such primes divide a unique one of the three rows. At fixed smaller primes the full combined demand is tight and supply tends to infinity in probability. This zero-density deletion also applies under the logarithmic subsequence and proves the announced product divisibility. The same argument transfers every fixed finite set of past offsets and fixed powers at its conclusion. [Rational bound for $\rho(88)$](cofinite_shifts.py) [Exact valuation transfer](../SmallRemainder.md)

## A lower-density result for a family of candidate third rows

If $\mathcal A$ has ordinary lower density $\delta>0$, a uniform union statement holds in ordinary **lower** density. Choose $v$ with $e_b(v)<\delta/8$ and write $q=\rho(v)$. For any finite set $F$ of $K$ distinct shifts let $Y=\sum_{h\in F}S_v(n-h)$ and $Z=\sum_{h\in F}S_v(n-h)(1-G_b(n-h))$. In every moving harmonic limit,

$$\mathbb EY=Kq,\quad\operatorname{Var}(Y)=Kq(1-q),\quad
\mathbb EZ\le Kq e_b(v),\quad \mathbb E1_{\mathcal A}\ge\delta.$$

The last inequality uses partial summation and the positive ordinary lower density of $\mathcal A$. Chebyshev and Markov give moving harmonic lower mass at least

$$\delta-\frac{16}{Kq}-4e_b(v)$$

for points of $\mathcal A$ having at least $Kq/2$ fully paid new rows. This is positive for $K>32/(\delta q)$ with the stated strict loss bound. It holds for every permitted moving average, so the event has positive ordinary lower density. Indeed if its ordinary counting function were $o(x_i)$ along a subsequence, taking $\omega(x_i)=\min(\log(3x_i),\sqrt{x_i/\max(1,A(x_i))})$ and extending to an allowed $\omega\to\infty$ would give harmonic mass tending to zero there. This family assertion supplies no lower-density conclusion for an individually prescribed third shift.
