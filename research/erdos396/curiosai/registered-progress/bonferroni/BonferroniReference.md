# A fixed Bonferroni order for the independent reference

Write $h=k+1$. For a sample $n\in[1,T]$, let $F_D(n)$ count the prime divisors $p>T^{1/D}$ such that doubling $n/p$ in base $p$ has no carry. The convention for $D=0$ in the registered filter $T<p^D$ gives an empty count for $T\ge1$. The count is also empty when $D=1$. Let $Z$ be the sum of the counts from $h$ independent uniform samples. In the proposed comparison, the independent reference uses scale $T$. Physical progression rows use scale $MT$.

For every fixed integer $D$ and every $J\ge8h$,
$$
\liminf_{T\to\infty}
 \mathbb E\sum_{j=0}^{2J+1}(-1)^j\binom Zj
 \ \ge\ (31/10368)^h-2^{-16h}\ >\ 2^{-(9h+1)}.
$$
In particular a single order $J=8h$ works. The more conservative $J=16h$ works with the same positive lower bound. The starting $T$ may depend on $D,J,k$, as allowed by the quantifiers.

## An explicit clean one-row mass from a published exact formula

Ford–Konyagin's Theorem 1, equation (1.1), identifies the actual density $c_1$ of $n\mid\binom{2n}n$ with $\mathbb E\prod_{i\ge1}(1-w(z_i))$, where $z_i=U_i\prod_{m<i}(1-U_m)$ for independent uniform $U_i$ and $w(z)=2^{1-\lfloor1/z\rfloor}$. On $U_1\in[1/3,1/2]$, $U_2\in[2/3,3/4]$, whose probability is $1/72$, the first two fragment sizes are at most $1/2$ and both success factors are at least $1/2$. The mass remaining after those two fragments is at most $(2/3)(1/3)=2/9$. Every subsequent fragment satisfies $z_i<1/4$. For $j=\lfloor1/z_i\rfloor\ge4$,
$$
 w(z_i)/z_i\le(j+1)2^{1-j}\le 5/8.
$$
The sum of all remaining failure probabilities is therefore at most $5/36$. The elementary product inequality $\prod_i(1-w_i)\ge1-\sum_iw_i$, first for finitely many then by a limit, bounds the tail product below by $31/36$. Hence $c_1\ge31/10368>2^{-9}$. At every prime dividing $n$, the identity $v_p\binom{2n}n=v_p\binom{2(n/p)}{n/p}$ follows by shifting the indices in Legendre's formula. Full divisibility implies $F_D(n)=0$. The independent reference consequently has $\liminf\Pr(Z=0)\ge c_1^h$. This rational lower bound is derived from the published exact formula and uses no numerical value from its tables. [Ford and Konyagin, *Divisibility of the central binomial coefficient*, Theorem 1 and (1.1)](https://arxiv.org/pdf/1909.03903v2)

## Factorial moments

For each fixed positive integer $r$ and fixed $D\ge2$, the one-row unordered factorial moment has limit
$$
 m_r(D)=\frac1{r!}\int_{\substack{1/D<z_i\le1\\ \sum_i z_i\le1}}
    \prod_{i=1}^{r}w(z_i)\,\frac{dz_i}{z_i}.
$$
Select $r$ distinct prime bases and divide by $r!$. Their product divides the single sample $n\le T$, which enforces the displayed simplex. On a trimmed band $1/(j+1)<z_i<1/j$ put $z_i=\log_Tp_i$. After imposing $p_i\mid n$, the no-carry criterion is $\{n/p_i^\ell\}<1/2$ for $2\le\ell\le j$; higher levels cannot contribute because $p_i^{j+1}>2T$. This condition works even when $p_i^2\mid n$. The single-row case of the affine progression estimate gives independent Haar measure for these coordinates and the asserted factorial integral after restoring the null boundary strips. For the giant band $1/2<z_i\le1$, the list of tested coordinates is empty and its weight is exactly $1$ in the limit. At the product boundary the integer counting measure normalized by $T$ is dominated tuple by tuple by $1/\prod p_i$. The small endpoint $1/D$ is fixed and strictly positive during every limit. On an initial interval one can apply the progression proof directly with variable $n\in[1,T]$. [Proof of the affine estimate](../../near-windows/complete-adjacent/verification/MixedMoments.md#affine-progression-estimate)

Set $m_0=1$. Dropping the simplex and the lower cutoff gives
$$
 m_r(D)\le\lambda^r/r!,\qquad
 \lambda=\sum_{j\ge1}2^{1-j}\log(1+1/j)\le 2\log 2<2.
$$
Indeed use $\log(1+1/j)\le1/j$ and the power series for $-\log(1-x)$ at $x=1/2$. Exact independence and the binomial convolution identity imply
$$
 \lim \mathbb E\binom Zr =
 \sum_{r_1+\dots+r_h=r}\prod_i m_{r_i}(D)
 \le (h\lambda)^r/r!.
$$
This estimate results from the marked tuple argument. Ford and Konyagin's explicit formula for the zero-count mass alone would not imply a factorial-moment tail.

For odd $s$ the partial sum $B_s(z)=\sum_{j=0}^{s}(-1)^j\binom zj$ obeys
$$
 0\le 1_{\{z=0\}}-B_s(z)\le \binom{z}{s+1}.
$$
At $z>0$ the difference is $\binom{z-1}{s}$, bounded by the right side by Pascal's formula. Put $r=s+1=2J+2\ge16h$. Since $r!\ge(r/e)^r$ and $e<3$, the moment bound gives $(h\lambda)^r/r!\le(3/8)^r<2^{-16h}$. Subtract this from the independent clean mass to obtain the claimed uniform lower bound. Thus $C=2^{9h+1}$ works for all sufficiently large $T$ for each fixed $D,J$.

## Proven and pending signed comparisons on progressions

For every fixed $M>h$ each pure single-row factorial moment on $M(t+1)-1-i$ has the identical limit $m_r(D)$. In the affine estimate take physical scale $X=MT$ and interval length $X/M$ in $t$. The selected primes are eventually coprime to $M$. Their product divides an integer at most $X$, and the normalized progression count is bounded by $1/P+1/T\le(1+M)/P$. The fixed coefficient $M$ affects the Fourier increment as a nonzero integer multiplier. This proves the full first-moment comparison for all $k,M,D$, and all pure terms in the other moments. Multisite terms restricted to the single global simplex $\sum z_i\le1$ likewise have the independent-profile integrand, by applying the affine estimate to the several forms. For positive exponents their selected primes are disjoint across distinct rows since common divisors divide the fixed difference of the offsets.

At $D=2$, each sample has at most one prime above $\sqrt X$ and absence of a cofactor carry holds at every $p>\sqrt{2X}$. Thus the failure count on each row differs from $1_{\{P^+(n)>\sqrt X\}}$ only on the strip $\sqrt X<p\le\sqrt{2X}$. This has vanishing expected divisor count on each fixed progression by the preceding progression bound and Mertens. The independent factorial moments tend to $\binom hj(\log2)^j$. As $2J+1\ge h$, all terms of order exceeding $h$ vanish exactly. The full signed comparison would imply that, for every fixed $M>h$, the $h$-row square-root-smooth pattern at $Mt-1,\ldots,Mt-h$ has upper ordinary density in $t$ at least $(1-\log2)^h$. In particular for $h=3$ the comparison needs common scales with the sum of pair-giant moments at least $3(\log2)^2-o(1)$ and the triple-giant moment at most $(\log2)^3+o(1)$. These giant selections can fall outside the global exponent simplex. The ordinary joint Dickman result for consecutive integers gives an unrestricted two-row unmarked law. It does not state this progression-conditioned three-row estimate.

There is a genuine mixed case at $h=2,M=3,D=2$. Write $G(y)=1_{\{P^+(y)>\sqrt y\}}$ and $A(Y)=\#\{y\le Y:y\equiv1\bmod3,\ G(y)G(y+1)=1\}$. On the moving harmonic interval $[x/\log x,x]$, replace the local cutoffs by $x^{1/2}$ with error tending to zero in normalized harmonic mass. Indeed all affected primes lie in a strip $x^{1/2-o(1)}<p\le(2x)^{1/2}$ of vanishing harmonic prime mass, and dyadic decomposition bounds their frequency by a constant times that mass since all dyads have size at least $x/\log x\gg\sqrt x$. Expand $G=1-S_2$ and $1_{y\equiv1\bmod3}=(\chi_0(y)+\chi_3(y))/2$ for the principal and quadratic real characters mod $3$. Each resulting weighted product is a binary correlation of real bounded multiplicative functions. Put the factor $1$ or $S_2$ at $y+1$ into the first slot of Teräväinen's Theorem 1.4 and $\chi(1\text{ or }S_2)$ at $y$ into its second slot, using shift $-1$. Its first slot satisfies the uniformity assumption by the smooth-number progression estimate (4.5); the second-slot mean is given by the same estimate. Together these terms give normalized moving logarithmic mean $(\log2)^2/3$ among all integers $y$. Partial summation now implies $\limsup A(Y)/Y\ge(\log2)^2/3$: an eventual upper bound smaller by $\epsilon$ gives the same smaller upper bound on the harmonic mean, up to $O(1/\log\log x)$. Adjust $Y$ to a multiple of $3$ and renormalize by the progression size. Switching local thresholds to fixed $\sqrt{3T}$ on an initial segment again costs $o(1)$ after first discarding $y\le\epsilon T$. We obtain the requested limsup lower comparison for $j=2$. The $j=1$ limit holds at every sufficiently large scale and all $j\ge3$ vanish, so the signed comparison holds at these parameters for every order. The same binary argument proves the second-moment limsup alone at $h=3,M=4,D=2$: each pair contains a unit residue modulo $4$, whose indicator is a linear combination of the two real characters, and summing the three harmonic pair identities precedes the ordinary limsup argument. [Teräväinen, *On binary correlations of multiplicative functions*, Theorem 1.4 and (4.5)](https://arxiv.org/pdf/1710.01195v2)

## The second moment on every fixed progression

The full first and second factorial moments converge to their independent references along arbitrarily large common scales for **all fixed $D,k,M$**. In the case $D=2,\ h=2$ all higher moments vanish, proving the full signed comparison at these parameters. The proof uses the residue mask in Tao–Teräväinen, Theorem 3.1(i), together with the affine simplex and half-budget digit centering. The choice of dyads and the orders for removing scale, endpoint and Fourier errors are detailed separately. [Common-scale second-moment proof](SecondMomentProgressions.md)

For adjacent physical rows an additional argument gives full ordinary convergence of the second factorial moment for every fixed cutoff and progression. Summing the grouped joint Dickman amplifier energies before estimating the kernel gives precisely the fixed lag restriction $1_{\{M\mid j\}}S(j)$. [All-scale fixed-residue unmarked profile law](FixedResidueJointBins.md)
