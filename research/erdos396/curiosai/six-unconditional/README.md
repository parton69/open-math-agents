# Unconditional prime ranges for six consecutive factors of the middle binomial coefficient

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

For some fixed $\varepsilon>0$, a positive lower density of nonnegative integer parameters $v$ give endpoints $N$ satisfying
$$v_p\left(\prod_{i=0}^{5}(N-i)\right)\le v_p\binom{2N}{N}$$
**at every prime $p\le N^{1/4+\varepsilon}$ and every prime $p>N^{499/1000}$ simultaneously.** In particular there are $\gg X^{1/4}$ distinct such endpoints up to $X$. Without the upper cutoff or the small positive gain in the lower exponent, the lower bound on parameter density is $0.11128455$. This is a paper result with independently executable exact polynomial checks. It assumes no conjecture about prime values.

Put $k=19404000v+7046561$, $x=(k^2-1123621)/(-2100)$ and $N=F(v)=(x^2-11881)/9240$. These are integral polynomials. Each of the six shifts is a positive fixed constant times two different primitive irreducible quadratics with positive discriminant. The twelve factors and their exact identities are checked by `verify.py`. Each divided derivative $D_mF=F^{(m)}/m!$ is nonzero at all roots for $1\le m\le4$. At the eight quadratics belonging to shifts 0,3,4,5, its remainder modulo the defining quadratic is nonconstant for $m=1,3$. At the other four it is nonconstant for $m=1,2,3$. Computing the remainder over $\mathbb Q$ proves these assertions without approximating the roots.

## The parameter-scale prime range

Let $v\le T$, and on a simple root $b$ of $F-i$ modulo a prime $p$ use $v=b+pu$ and $Q=(F(v)-i)/p$. Above the fixed bad primes each root belongs to just one shift. Any carry on doubling $Q$ supplies a carry on doubling $N=pQ+i$ when $p>2i$. The parameters with $p^2\mid\prod(F-i)$ for some good $Y<p\le CT$ cost at most $24T\sum_{p>Y}p^{-2}+24\pi(CT)$. This is $o_Y(T)+o_T(T)$. At each fixed $p$, outside arbitrarily small measure the demands are bounded and $F(v)$ has arbitrarily many available high carries. Indeed remove small neighborhoods of the finitely many $p$-adic roots of $F'\prod(F-i)$, split into residue balls with fixed derivative valuation, and use that the Taylor map with its linear coefficient scaled to a unit is a bijection on higher digits. Thus fixed deficient primes contribute zero density.

For $p=T^a$ with $0<a<1$ off band endpoints, put $d=\lfloor4/a-1\rfloor$, $r=\lfloor a/(1-a)\rfloor$, and $U=\{m:r<m\le d\}$. Monitor the fractional parts $Q/p^m$ at all $m\in U$ and all of the derivative orders marked irrational at the current root. A failure with squarefree demand lies in the lower-half box with an $O(1/p)$ boundary allowance. For a fixed nonzero Fourier mode with maximal active index $m\le4$, the phase is a polynomial of degree $m$ in $u$ with leading coefficient $h_mD_mF(b)/p$. On the uniform range $m\in U$ use Weyl's inequality with the exact reduced denominator $p$ and interval length $Z=T/p+O(1)$, so $p\ll Z^m T^{-c}$ on a trimmed band. For $m>4$ the phase has degree four with leading denominator exactly $p^{m-3}$; the definition of $d$ gives $p^{m-3}\ll Z^4 T^{-c}$. This high-index argument is due independently to @AmfixXx, event note #223618. For $m=1$ in the uniform range use the complete geometric bound $O(p/Z)$.

For a nonuniform marked index the leading coefficient is a root slope with positive nonsquare quadratic discriminant. Modulo $p$, $h_mD_mF(b)$ is an invertible affine image of the quadratic root outside fixed primes. Tóth's equidistribution theorem makes the resulting slopes equidistributed on prime-root pairs. Bounded Weyl differencing of order $m-1$ shows normalized cancellation outside finitely many short intervals around rationals of bounded denominator. Fix the number of shifts, shrink the exceptional intervals, then increase the number of shifts; partial summation transfers their negligible root frequency to harmonic prime averages on fixed power bands. This also applies to the geometric sum at $m=1$. Thus a given irreducible quadratic contributes weight $2^{-|U\cup I|}$ on $da/a$, where $I=\{1,3\}$ or $\{1,2,3\}$ is its set of marked orders. Its harmonic mean root count is one by quadratic splitting. The calculation uses a finite Fourier majorant before taking limits. The terminal strip up to $CT$ costs $O(\eta)$ when it starts at $T^{1-\eta}$, plus $O(\pi(CT)/T)$. [Tóth, *Roots of quadratic congruences*](https://academic.oup.com/imrn/article-abstract/2000/14/719/667937)

For $a<1/2$ all $d$ indices are uniformly available and $d\ge7$. One can truncate the infinitely many bands by first handling very small $a$ by complete periods: conditional on a simple root the map $u\mapsto Q$ permutes each residue ring modulo $p^j$. For $p$ in a dyadic logarithmic band take $j$ proportional to $\log T/\log p$, with $p^{j+1}\le T^{1/2}$, so period endpoint errors summed over $p\le T^\eta$ are $o(T)$ for $\eta<1/4$. The box frequency is at most $((p+1)/(2p))^j$. Summing logarithmic bands gives a vanishing normalized cost as $\eta\downarrow0$. The nonterminal bands are as follows.

| Range of $a$ | Total weight for twelve quadratics |
|---|---|
| $(1/2,4/7)$ | $3/16$ |
| $(4/7,2/3)$ | $3/8$ |
| $(2/3,3/4)$ | $5/4$ |
| $(3/4,4/5)$ | $5/4$ |
| $(4/5,1)$ | $5/2$ |

Write $S_7=\sum_{d\ge7}2^{-d}\log((d+2)/(d+1))$. A union bound gives remaining lower density
$$\eta_0=1-12S_7-\tfrac3{16}\log(8/7)-\tfrac38\log(7/6)-\tfrac54\log(6/5)-\tfrac52\log(5/4)
=0.1112845541\ldots$$
at all $p\le CT$ for any fixed $C$. The two adjoining weight-$5/4$ bands have been combined.

## The two improvements

Greg Martin's inequality (7) bounds, for a product of $s$ distinct irreducible polynomials of common degree $g$, the upper proportion of parameters up to $T$ where a prime factor exceeds a constant times $T^{g-\delta}$ by $2s\delta/(1-\delta)+o(1)$. Fixed divisors can be divided out on residue classes as in the paper. This estimate bounds the discarded parameters directly, so the surviving sets need no density limit. Here $s=12$, $g=2$, and $\delta=1/245$, giving loss $24/244$ and a remaining margin $\eta_0-24/244>0.0129$. Restrict to $v\ge cT$ with $c>0$ smaller than this margin. Since $N\asymp T^4$ there and $2-1/245<4(499/1000)$, all primes above $N^{499/1000}$ are absent from the six shifts eventually. [Greg Martin, *Lower bounds for the number of smooth values of a polynomial*, Proposition 6 and equation (7)](https://arxiv.org/pdf/math/9807102)

Each of the twelve quadratics has positive nonsquare discriminant. Apply the quadratic-modulus root and upper-bound sieve estimate from the companion quartic note: for a fixed such polynomial $H$, uniformly for $T\le Y\le T^{1.01}$ the count of $v\le T$ and primes $Y<p\le2Y$ with $p\mid H(v)$ is $O_H(T/\log T)$. Its proof uses Ngo's composite-modulus exponential-sum bound with simultaneous sieve level and Fourier truncation $Y^{1/20}$, followed by a dimension-one upper-bound sieve; it needs no quantitative prime-modulus Tóth theorem. Summing over twelve polynomials and dyadic intervals to $T^{1+\gamma}$ costs $O_F(\gamma T)+o(T)$ with implied constant independent of small $\gamma>0$. Choose $c$ and then $\gamma$ small enough to retain the strictly positive margin. Since $F(v)\ll T^4$, $N^{1/4+\gamma/8}\le T^{1+\gamma}$ eventually. Monotonicity for large $v$ gives the count of distinct endpoints. [Hieu T. Ngo, *On roots of quadratic congruences*](https://arxiv.org/abs/2107.13301)

The interval between the two stated powers remains unresolved. Reproduce all polynomial and band calculations with `python3 verify.py`. The real-number approximations displayed in its output accompany exact rational weights and the absolutely convergent series above.
