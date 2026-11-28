# The lower eighth-root range on the degree-eight four-consecutive family

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 28 November 2026.

Use the degree-eight integer polynomial $F(v)=N$ and the large-prime result of `four-consecutive-lift.md`. The lower density of parameters at which every prime $p\le N^{1/8}$ meets its entire four-consecutive valuation requirement is at least $0.67883$. The same parameters automatically meet every requirement at $p>18 N^{1/4}$. Thus $\gg X^{1/8}$ distinct $N\le X$ have all their deficient primes confined to $(N^{1/8},18N^{1/4}]$. The lower-prime estimate is a paper proof. The upper-prime theorem has a Lean proof.

## Which digits to count

Set $T$ to the parameter bound. Write $W=\prod_{i=0}^3(F-i)$. Outside a fixed finite set every root $b\pmod p$ of $W$ belongs to a unique shift $i$ and is simple. At $v=b+pu$ put $Q=(F(v)-i)/p$, where $u$ runs over an integer interval of length $Z=T/p+O(1)$. When $p>2i$ and $p\mid W(v)$, the base-$p$ digits of $Q$ appear above the units digit $i$ of $F(v)$. A digit of $Q$ above $(p-1)/2$ forces a carry by Kummer. We treat $p^2\mid W(v)$ as an exceptional case, just as in the preceding paper.

For a set $J\subset\{1,\ldots,8\}$ study the torus vector $(Q/p^j)_{j\in J}$ modulo one. A deficient parameter with squarefree local demand must belong to $[0,1/2+1/(2p)]^J$. If every fixed nonconstant integer Fourier mode has a normalized sum tending to zero, that box has limiting upper frequency $2^{-|J|}$. One may use a fixed trigonometric majorant of a slightly wider closed box, with integral as close to $2^{-|J|}$ as desired, and then send its excess to zero.

For a Fourier mode $(h_j)$ let $m$ be its highest nonzero index. Modulo integers its phase is a polynomial in $u$ of degree at most $m$, with highest coefficient
$$\frac{h_m}{p}\,D_m F(b),\qquad D_mF=F^{(m)}/m!.$$
Indeed $Q=Q(0)+\sum_{k=1}^8 p^{k-1}D_kF(b)u^k$ on the residue class. Terms of order $k>m$ are integers in the phase. The arithmetic checks below show that outside finitely many primes $D_mF(b)$ is always nonzero. This applies to the actual affine parameter $v$ since its fixed slope only multiplies the derivatives by nonzero rational constants.

## Lower and middle ranges by uniform Weyl estimates

@AmfixXx independently developed the high-digit Weyl method for the Balog–Wooley monomial family and publicly posted it in Left to Solve note #223618 at 22:57 UTC, before this manuscript. Their result reaches the full parameter scale for that all-length family. In the degree-eight family here, the prime-root mean is 14 and the near-parameter-scale range uses the additional quadratic-slope average below.

For $p\le T^{1/4}$ use the earlier finite Fourier completion with shells $d\ge7$. Their normalized cost is at most $14 S_7$ where $S_7=\sum_{d\ge7}2^{-d}\log((d+2)/(d+1))$. The zero-width common power boundaries in what follows can first be removed inside strips of exponent width $\eta$. Their total cost is $O(\eta)$ by the root-count bound. Let $\eta$ decrease to zero at the end.

For each pair $(j_0,j_0/(j_0+1))$ with $j_0=1,2,3,4$, use $J=\{j_0,\ldots,8\}$ up to the indicated upper power of $T$. For $j_0=1$ start at power $1/4$, and thereafter start at the preceding upper power. Every mode with $m\ge2$ satisfies the classical Weyl bound, uniformly in the lower coefficients,
$$\left|\frac1Z\sum_u e(P_m(u))\right|\ll_{m,\epsilon}Z^\epsilon(1/p+1/Z+p/Z^m)^{2^{1-m}}.$$
The rational leading coefficient has reduced denominator $p$ away from a finite set depending on the mode. On each such trimmed band, $Z^m/p$ grows by a positive power of $T$ since $m\ge j_0$. A sufficiently small fixed $\epsilon$ gives uniform cancellation. If $m=1$, a geometric sum gives $O(p/Z)$, sufficient below the trimmed power $1/2$. Thus the successively monitored digit counts are 8, 7, 6, 5, respectively. The localized harmonic root mean is 14. [R. C. Vaughan, The Hardy–Littlewood Method, Lemma 2.4](https://assets.cambridge.org/97805215/73474/excerpt/9780521573474_excerpt.pdf)

## The range near the size of the parameter

For $T^{4/5}<p<T^{1-\eta}$, the interval length still tends to infinity but may be any power. We use the prime-modulus equidistribution of roots of an irreducible real quadratic. The following consequence explains the needed uniformity in the lengths and in the lower coefficients.

Suppose that for every $j\in J$, at a complex root $b_0$ of a fixed irreducible factor $H$ of $W$, the number $D_jF(b_0)$ has algebraic degree two and is real. For each fixed Fourier mode with top index $m$, the normalized sum is $o(1)$ after harmonic prime-root averaging, with an error uniform in $Z\ge T^\eta/2$ and arbitrary lower coefficients. At any sufficiently large $p$ the slope residue $h_mD_mF(b)\bmod p$ is a root of a fixed irreducible real quadratic integer polynomial, the primitive minimal polynomial of $h_mD_mF(b_0)$. This follows by reducing the divisibility in $\mathbb Q[X]$ of its composition with $h_mD_mF(X)$ by $H(X)$. At most $\deg H$ roots of $H$ can map to any particular slope.

Here is a direct qualitative estimate. For any prescribed $\delta>0$, repeated van der Corput differencing with a fixed bound $K=K(m,\delta)$ on all shifts makes the normalized absolute value at most $\delta$ for all sufficiently long intervals, except possibly when $\|m! n\alpha\|<\gamma$ for one of finitely many positive integers $n\le K^{m-1}$; here $\alpha=(h_mD_mF(b)\bmod p)/p$. In detail, after $m-1$ differencings all retained nonzero shifts $1\le k_i\le K$ give a linear geometric sum of size $O(1/\|m!k_1\cdots k_{m-1}\alpha\|)$. The truncation terms are $O_m(1/K)$ before taking the iterated square roots, and the endpoints cost $O_m(K/Z)$. For $m=1$ the single geometric bound suffices. First fix $K$, then take $\gamma$ as small as desired, then let $T\to\infty$. Tóth's theorem bounds the proportion of slope roots in these finitely many fixed arcs by their total measure in the limit; that measure tends to zero with $\gamma$. The bounded lifting multiplicity allows the same exceptional-set conclusion for $H$, including a quartic $H$. Partial summation of the prime counting statement yields the harmonic bound on every fixed power band. A finite Fourier majorant uses only finitely many such modes. This proves the digit-box upper frequency $2^{-|J|}$ after averaging. The strip from $T^{1-\eta}$ to $CT$ contributes $O(\eta)+o(1)$ by trivial counting. The fixed constant $C$ can be chosen so $F(v)^{1/8}\le CT$ for every $v\le T$. [Á. Tóth, Roots of quadratic congruences, IMRN 2000](https://academic.oup.com/imrn/article-abstract/2000/14/719/667937)

For the finite arithmetic certificate write $s=51840v+1061$ and
$$3627970560000F=28398241s^8-11037190324s^6+1570992898326s^4-96886708010644s^2+2188128259904401.$$
The factors and irreducibility proofs are in `four-consecutive-lift.md`. The script `check_lifted_digits.py` does exact polynomial division over the rationals. Every derivative of order 1 through 8 is nonzero at each root. The eight centered quadratic factors have an irrational linear derivative remainder at orders $1,3,5,7$. The four shifted quadratics have an irrational linear remainder at every order 1 through 7. The two even quartics have remainders $a s^2+b$ with $a\ne 0$ at orders $2,4,6$. Here $s^2=(7093\pm180\sqrt d)/73$ with $d=97,193$, so this last quantity also has real quadratic degree. This proves the slope hypothesis for each selected index. Each irreducible factor has mean one prime root, by Chebotarev and Burnside; the bounded multiplicity estimate above is used only for the exceptional arcs, so it does not inflate the main term. The bad weight per logarithmic interval is therefore $8/16+4/128+2/8=25/32$.

## Bound and quantifiers

Combining the five power bands with the small-prime shells gives a lower parameter density of
$$1-14S_7-\frac{14}{256}\log 2-\frac{14}{128}\log(4/3)
-\frac{14}{64}\log(9/8)-\frac{14}{32}\log(16/15)-\frac{25}{32}\log(5/4)
=0.6788339347\ldots.$$
For each fixed prime the exceptional valuation has zero density as in the preceding paper. For good primes $Y<p\le CT$, the number of parameters with $p^2\mid W$ is at most $32 T\sum_{p>Y}p^{-2}+32\pi(CT)=o_Y(T)+o_T(T)$, since the roots are simple. The $O(1)$ errors from root-class interval lengths likewise sum to $o(T)$. The first moment of the number of deficient primes bounds the density of parameters with any failure. All cutoffs and majorants can be fixed before taking $T\to\infty$, followed by their indicated limits. The monotonic degree-eight parametrization supplies the stated endpoint count.
