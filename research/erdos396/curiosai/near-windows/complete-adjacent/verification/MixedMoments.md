# Mixed moments in the two-tag proof of adjacent divisibility

Let $X<n\le2X$, $m=n-1$, $I=(a,b]=(81/1000,1/12]$, $L=\log(b/a)$, $M=L^2/2$. The same proof applies to $a=13/160$. Both endpoints lie strictly above $1/13$ and below $b$, and $13a>1$ in each case. Replacing $(X,2X]$ by $[X,2X)$ changes at most two summands, each of size $O(1+\log X)$ since $W$ is bounded and each positive integer has at most $\log_2(2X)$ distinct prime divisors. The normalized limits therefore agree with the Lean dyadic convention. All exponents are measured against $\log X$. Put $W=\binom{K_I(m)}2$, using the count of distinct prime divisors in $I$, and $S_v(k)=1_{\{P^+(k)\le X^{1/v}\}}$. Let $C(k)$ count deficient bases $p\mid k$, meaning $v_p(k)>v_p(\binom{2k}k)$, and $C_{\le c}$ restrict this to $p\le X^c$. Write $w(z)=2^{1-\lfloor1/z\rfloor}$ off reciprocal endpoints. With $E$ denoting the dyadic mean, the carry terms in the weighted sieve satisfy
$$
\begin{aligned}
 \lim E\,W S_{11}(n) C_{\le1/3}(m)
  &=\rho(11)M\left(\int_0^{1/3} w(z)\,\frac{dz}{z}+2^{-10}\right),\\
 \lim E\,W S_{11}(n) C(n)
  &=M\int_0^{1/11} w(z)\rho(11(1-z))\,\frac{dz}{z}.
\end{aligned}
$$

## Unmarked input and local coordinates

Proposition 2.2 and §11.1 of *The joint Dickman law for consecutive integers* give independence in the limit of bounded functions of two consecutive rows' unmarked counts in bins with rational endpoints. Refine to a common grid of denominator $J$. The two bin character vectors in (11.1) are chosen independently. Distinct-base and multiplicity counts in bins above $d>0$ differ on a set of density $O(\sum_{p>X^d}p^{-2})=o(1)$. Subtract the initial-segment laws at $2X$ and $X$. Changing scales from $2X$ to $X$ costs $o(1)$ by Mertens on the endpoint strips and the elementary bound $2X/p$ for the number of multiples up to $2X$. This also treats the top strip $(X,2X]$. Hence §11.1 applies on dyads. The same argument permits integer rounding, fixed translations and rational endpoint approximation. [OpenAI, Proposition 2.2 and §11.1, pp. 8–9 and 77–79](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf)

On a compact subband of $1/(j+1)<z<1/j$, if $k\asymp X,\ p\mid k,\ p^2\nmid k$, Legendre's formula identifies deficiency with
$$
 \prod_{\ell=2}^j 1_{\{\{k/p^\ell\}<1/2\}}=1 .
$$
The first level contributes zero and $p^{j+1}>2k$ eventually. The Haar average of this box is $2^{1-j}$, and its boundary is null. [Ford and Konyagin, *Divisibility of the central binomial coefficient*, §§3–5](https://arxiv.org/pdf/1909.03903v2)

## Affine progression estimate

Take finitely many forms $A_i t+B_i$, allowing repeats, with fixed integers $A_i\ne0,B_i$, and an interval in $t$ of length $cX+O(1)$, $c>0$. Select pairwise distinct $p_i\mid A_i t+B_i$, with exponents $z_i\ge d>0$ on a Jordan-measurable region of $\sum_i z_i\le1$. In fixed reciprocal bands write $j_i=\lfloor1/z_i\rfloor$. On dividing the tuple count by $X$, its joint limiting measure is
$$
 c\prod_i\frac{dz_i}{z_i}\prod_i dV_i,\qquad
 V_i=(\{(A_i t+B_i)/p_i^\ell\})_{2\le\ell\le j_i},
$$
with independent Haar probability at each torus. Here and below, restrict the expression to the specified exponent region.

Put $P=\prod p_i,\ S=\sum z_i$. CRT gives one class mod $P$ for sufficiently large primes, whose count is $cX/P+O(1)$. Since $P\le X$, its normalized contribution is everywhere $O(1/P)$. Mertens gives weak convergence of the product harmonic prime measure on compact positive-exponent boxes to the absolutely continuous product measure. The harmonic contribution from repeated selections is $o(1)$ by summing $p^{-2}$. Thus arbitrarily thin strips about any finite union of proper hyperplanes cost arbitrarily little in limsup. This includes $S=1$, even at a budget allowing exact equality. Away from that strip the zero Fourier mode has relative counting error $O(X^{-\epsilon})$.

For frequencies $u_{i\ell}$ the increment on the CRT class is
$$
 \vartheta=P\sum_{i,\ell} A_i u_{i\ell}p_i^{-\ell}.
$$
For each active slot let $r_i$ be its least active $\ell$. Trim around the sets $S=r_i z_i$, $r_i z_i=r_h z_h$ for distinct active $i,h$, the reciprocal endpoints, and $S=1$. All are proper hyperplanes since $r_i\ge2$ and the prime slots are distinct. In the case $S-r_i z_i<0$ for every active $i$, the largest term dominates, $\|\vartheta\|\asymp P/p_i^{r_i}$, and the length of the progression times this norm is $\asymp X/p_i^{r_i}\gg X^\epsilon$ for a fixed positive margin after trimming. Geometric summation then saves a power relative to the progression length.

Otherwise fix a slot $i$ with $S-r_i z_i>\epsilon$, fix the other primes, and take a dyadic interval $Y<y\le2Y$ meeting this large-term range for $p_i$. Writing $P'=P/p_i$, the increment as a function of $y$ is
$$
 f(y)=C y+P'\sum_{\ell\ge r_i} A_i u_{i\ell}y^{1-\ell}.
$$
Let $T=P'Y^{1-r_i}$. Then $X^\epsilon\ll T\ll X$ and $Y\gg X^d$. For fixed $D\ge3$, on the whole dyadic interval the least inverse power fixes the sign of $f^{(D)}$ and gives $|f^{(D)}|\asymp T/Y^D$. The remaining terms are relatively $O(1/Y)$. Choose $D>3/d$. For $1\le h\le X^\eta$, $\eta>0$ sufficiently small, the higher derivative theorem applied to $hf$ or $-hf$ bounds the absolute normalized exponential sum by fixed positive powers of $Y^{-1}, hT/Y^D,1/(hT)$, taking a constant times the maximum. Each base is power-saving uniformly in the other primes and $h$. Erdős–Turán discrepancy consequently bounds the count of integers in the dyadic interval satisfying $\|f(y)\|\le X^{-\eta'}$ by $O(YX^{-\delta})$, for fixed small $\eta'>0$ and suitable $\delta>0$. Their prime subset has harmonic mass $O(X^{-\delta})$. Sum over the $O(\log X)$ dyadic intervals and the bounded harmonic masses at the other slots. Taking a finite union over the choice of active slot leaves $o(1)$ exceptional tuple mass. On all other tuples take $\eta'$ smaller than the margin for $1-S$ and use geometric summation. Fourier approximation and strip restoration conclude the affine estimate. [Arias de Reyna, *Explicit van der Corput’s d-th derivative estimate*, §1, equation (2)](https://arxiv.org/html/2407.02094v1)

## Deficiency at the lower row

Initially restrict the candidate bad prime to a fixed positive lower exponent and finitely many trimmed reciprocal subbands. Expand $W C_{\le1/3}(m)$ into an ordered pair of tags carrying a factor $1/2$, and one candidate distinct from the tags, or coincident with one of them. Handle a fixed Fourier mode of the candidate box on each subband. Setting $F(k)$ equal to the corresponding single-row tuple sum, consider $f(t)=1_{\{X<t\le2X\}}F(t-1)$. These functions are bounded uniformly in $X$ at fixed exponent cutoffs. In passing to trigonometric polynomials, bracket the box by continuous majorants and minorants with arbitrarily small integral gap, then approximate uniformly. By the one-row affine estimate the error costs arbitrarily little in normalized expectation, including after multiplication by $0\le S_{11}\le1$.

For distinct fixed dilation primes $r,s$, the tuples at $ru-1,su-1$ are disjoint for large $X$ because their gcd divides $r-s$. The sum of exponents of each tuple is at most $2b+1/3=1/2$, also covering the coincidences. Hence the full CRT modulus is at most $X$. The affine estimate on the intersection of the two rescaled supports gives $\sum_u f(ru)\overline{f(su)}=o_{r,s}(X)$ for every nonzero mode, since that mode integrates to zero at the first row. The interval intersection is empty or has fixed positive length times $X$, up to negligible endpoints.

For a finite set $\mathcal R$ of dilation primes put $H=\sum_{r\in\mathcal R}1/r,\ R(t)=\sum_{r\in\mathcal R}1_{r\mid t}$. Pairwise divisibility counts give $\sum_{t\le U}|R(t)-H|^2\le U H+O_{\mathcal R}(1)$. Take $g_X=S_{11}$, a completely multiplicative function. By Cauchy–Schwarz and factoring $g_X(ru)$,
$$
 H\sum_t g_X(t)f(t)
 =\sum_{u\le2X}g_X(u)\sum_{r\in\mathcal R}g_X(r)f(ru)
   +O(X\sqrt H)+o_{\mathcal R}(X).
$$
A second Cauchy–Schwarz in $u$ bounds the main sum by $O(X\sqrt H)+o_{\mathcal R}(X)$. Indeed the diagonal in the squared inner sum is $O(XH)$ by $u\le2X/r$, and each off-diagonal is $o_{\mathcal R}(X)$. Constants in the $O(X\sqrt H)$ terms are independent of $\mathcal R$. Taking $X\to\infty$ first and then $H\to\infty$ proves cancellation.

The zero digit mode is unmarked at both rows. Factor by §11.1. At the lower row, counting multiples of the distinct three-prime products (all $\le X^{1/2}$) gives $M\int w(z)\,dz/z$ over the allowed candidate exponents. The two coincidences give $2M\,2^{-11}$, since $1/13<a<b=1/12$ and $w=2^{-11}$ on the interior. Restoring all cutoffs gives the first asserted formula.

## Deficiency at the upper row

On $S_{11}(n)$ all candidate upper primes $q$ have exponent $\le1/11$. For $q$ restricted to one positive, trimmed subband and a fixed nonzero frequency vector $k$, write $n=qu$ and set
$$
 F(q,u)=1_{\{X<qu\le2X\}}W(qu-1)\,
 e\!\left(\sum_{\ell=2}^j k_\ell qu/q^\ell\right),
$$
where $W(v)$ denotes the same unordered pair count at argument $v$. The sum for this mode is $T_X=\sum_q\sum_u g_X(q)g_X(u)F(q,u)$. On its support $|F|\le66$, since thirteen divisors exceeding $X^{81/1000}$ have product exceeding $2X$ eventually. The box approximation error is at most $66$ times the one-row single-slot error.

Apply the divisor-count replacement in $u$ for each labelled $q$, on $u\le2X/q$. This length tends to infinity uniformly, and $\sum_q1/q=O(1)$ at fixed cutoff. Summing the replacement errors thus costs $O(X\sqrt H)+o_{\mathcal R}(X)$. Its principal part is
$$
 \sum_{q,v}g_X(q)g_X(v)\sum_{r\in\mathcal R}g_X(r)F(q,rv),\qquad v\le2X/q.
$$
Apply Cauchy–Schwarz in the pair $(q,v)$, whose counting mass is $O(X)$. In the squared inner sum the prime $q$ is shared. The diagonal costs $O(XH)$ by $v\le2X/(qr)$. For fixed $r\ne s$, set $t=qv$. The two copies of $W$ select prime pairs at $rt-1,st-1$. Every tag is coprime to $q$. Primes at the two lower forms are disjoint for large $X$ since the gcd divides $r-s$. Together with the one copy of $q\mid t$, their exponent sum is at most $4b+1/11=14/33<1$. The phase at the common prime is exactly
$$
 e\!\left((r-s)\sum_{\ell=2}^j k_\ell t/q^\ell\right).
$$
This nonzero frequency on the $t$-row integrates to zero by the affine estimate for the three forms $t,rt-1,st-1$. Each off-diagonal therefore costs $o_{\mathcal R}(X)$, and the preceding Cauchy–Schwarz calculation and $H\to\infty$ give $T_X=o(X)$.

For the zero mode the test at $n$ is unmarked, namely $S_{11}(n)\sum_{q\mid n}w(\log_X q)$ on the retained candidate range. Factor it from $W(m)$ by §11.1. Removing $q$ from $n$ leaves a cofactor in $(X/q,2X/q]$ with unchanged smoothness cutoff $X^{1/11}$, since $q\le X^{1/11}$. The cofactor count is uniformly
$$
 (X/q)\big(\rho(11(1-\log_Xq))+o(1)\big).
$$
Indeed Lemma 11.1 of the same paper gives $\Psi(T,T^{1/u})/T\to\rho(u)$ at fixed $u>1$. Monotonicity in $u$ and continuity of $\rho$ give uniformity on compact subintervals of $(1,\infty)$ by a finite grid. Apply it at $T=X/q,2X/q$, where the two $u$'s differ by $O(1/\log X)$. Mertens and tail restoration give the second asserted formula. This computation derives the marked smooth-row expectation directly from the shared-prime cancellation and the unmarked cofactor count.

## Exhaustion and the other two terms

For fixed $p$, $v_p(n)$ is tight. Any fixed number of low digits becomes asymptotically uniform, and each digit at least $p/2$ forces a carry on doubling. Taking more digits gives $v_p(\binom{2n}n)\to\infty$ in probability. Thus each fixed prime is deficient with probability tending to zero. The expected number of deficient repeated bases with $p>Y$ is at most $2\sum_{p>Y}p^{-2}$ by counting multiples of $p^2$ up to $2X$. This controls all deficient repeated bases in first moment.

For simple $p\mid n$, put $n=pu,\ j=\lfloor\log(2X)/\log p\rfloor$. Deficiency requires that all of the lowest $j-1$ digits of $u$ be too small to force a carry. In complete blocks of length $p^{j-1}$ their fraction is at most $(2/3)^{j-1}$, including $p=2$. Since $p^{j-1}\le2X/p$, counting the partial final block by one whole block gives a normalized bound $4(2/3)^{j-1}/p$. In a fixed $j$ band one has $\sum1/p=O(1)$ uniformly in $j,X$. Indeed for $y=(2X)^{1/(j+1)}\ge2$ the band lies in $(y,y^2]$, where partial summation of Chebyshev gives the bound. For smaller $y$ the primes lie below $4$. Summing the geometric tail shows
$$
 \lim_{d\downarrow0}\limsup_{X\to\infty} E\,C_{\le d}(n)=0.
$$
The upper counting interval $1\le m\le2X$ proves the same for $m=n-1$. Both omitted first moments can be multiplied by $W\le66$. On fixed positive-exponent supports, the exceptional event $p^2\mid n$ or $p^2\mid m$ for some $p>X^d$ has probability $o(1)$, so replacing actual deficiency by the carry box is valid in the presence of bounded counts. The one-row harmonic first moment and the bounded number of tuples justify restoring strips at reciprocal endpoints before letting $d\downarrow0$.

The remaining two limits use §11.1 for the unmarked functions. At $m$ peel the two tags in $W(m)S_3(m)$ and use the same uniform cofactor count, now with cutoff $X^{1/3}$. This gives
$$
 \lim E\,S_{11}(n) W S_3(m)
 =\frac{\rho(11)}2\int_{I^2}\rho(3(1-x-y))\,\frac{dx\,dy}{xy}
 \ge \rho(11)M\rho(3(1-2a)).
$$
The fourth-moment correction is $\lim E\,S_{11}(n)\binom{K_I(m)}4=\rho(11)L^4/24$, as the four distinct tagged primes have total exponent at most $1/3$.

Write $\mu=\int_0^{1/3}w(z)\,dz/z,\ \theta=\int_0^{1/11}w(z)\rho(11(1-z))\,dz/z$. Since $W\le3+3\binom{K_I(m)}4$, the pointwise sieve for fully paid smooth pairs can be seen directly. Put $G=S_{11}(n)S_3(m)1_{\{C(n)=C(m)=0\}}$. Then
$$
 3G\ge S_{11}(n)\left[W\left(S_3(m)-C_{\le1/3}(m)-C(n)\right)-3\binom{K_I(m)}4\right].
$$
If $S_{11}=0$ both sides are zero. On $S_{11}=1,G=0$ the bracket is nonpositive because every lower deficiency on $S_3$ is counted by $C_{\le1/3}$. On $G=1$ it is at most $3$ by the tag inequality. Taking means yields the dyadic lower bound
$$
 \frac M3\big[\rho(11)(\rho(3(1-2a))-\mu-2^{-10})-\theta\big]
 -\frac{\rho(11)L^4}{24}.
$$
The supplied rational certificate rounds this down to $1111007473570249/10^{34}>2^{-63}$. Decompose $[1,x]$ into finitely many consecutive dyads at its upper end, then send the number of dyads to infinity, to obtain the same ordinary lower bound. Finally $B(n)/B(n-1)=2(2n-1)/n$ is a $p$-adic unit at odd $p\mid n-1$, and gains one power at $2\mid n-1$. Thus payment of $n$ in $B(n)$ and $n-1$ in $B(n-1)$ gives $n(n-1)\mid B(n)$ by coprimality.
