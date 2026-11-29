# Second factorial moments on fixed progressions at common scales

Fix $h\ge1$, $M>h$ and $D\ge2$. Let $X=MT$. For $t=1,\ldots,T$, put $v_i=Mt-i$, $1\le i\le h$. Let $F_X(v)$ count distinct $p\mid v$ with $p>X^{1/D}$ for which doubling $v/p$ in base $p$ has no carry. Define
$$
 A_j(T)=T^{-1}\sum_{t=1}^T\binom{\sum_iF_X(v_i)}j.
$$
The independent reference $R_j(T)$ is the same binomial moment of $h$ independent integers uniform in $[1,T]$, each using cutoff $T^{1/D}$. For $D=0,1$, the registered comparison uses the filter $X<p^D$, and all positive moments vanish once $T\ge1$.

Write $w(z)=2^{1-\lfloor1/z\rfloor}$ away from reciprocal endpoints,
$$
 \lambda_D=\int_{1/D}^1w(z)\,\frac{dz}{z},\qquad
 m_2(D)=\frac12\int_{\substack{x,y>1/D\\ x+y\le1}}
     w(x)w(y)\frac{dx\,dy}{xy}.
$$
For every fixed $h,M,D$, there are arbitrarily large **common** scales $T$ along which
$$
 A_1(T)-R_1(T)\longrightarrow0,\qquad
 A_2(T)-R_2(T)\longrightarrow0,\qquad
 R_2(T)\longrightarrow h\,m_2(D)+\binom h2\,\lambda_D^2 .
$$
The first difference converges on all scales. In fact every individual pair contribution to $A_2$ converges on the same selected sequence of scales.

## Single-site terms and medium pairs

Each row's first and pure second factorial moment tends to $\lambda_D$ and $m_2(D)$ on all scales. Select one or two distinct primes dividing the row and apply the single-row affine simplex on $1\le t\le X/M$ at physical scale $X$. Each product $P$ divides the same row and is $\le X$. For fixed $M$, all selected primes are eventually coprime to $M$ and the normalized count on one CRT class is at most $1/P+1/T\le(1+M)/P$. The simplex boundary at $\sum z_i=1$, reciprocal endpoint strips and changes between upper/lower open conventions have vanishing limiting harmonic mass. The reference moments at scale $T$ obey the same formula. The calculation of the no-carry box uses the digits $\{v/p^\ell\}$ at $2\le\ell\le\lfloor1/z\rfloor$. [One-row factorial moments](BonferroniReference.md#factorial-moments) [Affine simplex proof](../../near-windows/complete-adjacent/verification/MixedMoments.md#affine-progression-estimate)

Write each $F_X(v)$ as a sum of medium primes $X^{1/D}<p\le\sqrt X$ and giant primes $\sqrt X<p\le X$. Define $\lambda_{\rm m}=\int_{1/D}^{1/2}w(z)\,dz/z$, taken as zero for $D=2$, and $\lambda_{\rm g}=\log2$, so $\lambda_D=\lambda_{\rm m}+\lambda_{\rm g}$. In any row there is at most one giant prime. Outside $\sqrt X<p\le\sqrt{2X}$ every such prime has zero cofactor carries. On a fixed progression the expected count of divisors in that strip is $o(1)$ by Mertens and $1/P+1/T\le(1+M)/P$. All relevant first and second moment weights are bounded in terms of $h,D$. We can therefore replace the giant count by $1-S_X(v)$, where $S_X(v)=1_{P^+(v)\le\sqrt X}$.

For medium primes selected at two different rows, the contributing bases are eventually disjoint, since a common prime would divide the nonzero fixed shift difference. Their total exponent is at most $1$. The two-form affine simplex gives the mixed medium/medium limit $\lambda_{\rm m}^2$ on every scale. Equality at the product boundary is allowed by the same progression bound.

## Removing a medium digit test against opposite smoothness

For two distinct rows switch to a physical variable $y$ at the smooth row, writing the other row as $y+c$ with fixed nonzero $c$, and retaining $y\equiv b\bmod M$ and $y\le X+O(1)$. Fix one medium reciprocal subband and replace the zero-carry box there by its Haar average $w$. The replacement has $o(1)$ error when multiplied by $1$ or $S_X(y)$, in the ordinary average on this progression. Here is a proof.

For a single nonzero Fourier mode of the digit coordinates, write $f(y)$ for the medium-slot sum at $y+c$, times the support indicator and the mask $1_{\{y\equiv b\bmod M\}}$. It is bounded at the fixed cutoff. For fixed distinct dilation primes $r,s$, the product $f(ru)\overline{f(su)}$ restricts to $ru\equiv su\equiv b\bmod M$. This is a union of at most $M$ fixed residue classes in $u$. The two selected primes in $ru+c$ and $su+c$ are distinct for large $X$ since their common divisor divides $c(r-s)$. Their product is at most $X$. On writing $u=Mv+a$ in each allowed class, the affine simplex integrates the first nonzero frequency to zero. The interval in $v$ has fixed positive length times $X$ up to $O(1)$, or is empty. Thus the off-diagonal is $o_{r,s,M}(X)$. The elementary finite-prime Kátai inequality gives $o(X)$ correlation against either of the bounded completely multiplicative tests $1,S_X$. First take the scale limit for a fixed finite set of dilation primes, then let their reciprocal sum tend to infinity. Upper/lower continuous approximations to the box control the error in the original mixed moment by bounded weight times the one-row Haar mass of a thin neighborhood of its boundary. Restore reciprocal endpoints by the fixed-cutoff harmonic prime bounds. This proves the replacement, with order of limits independent of the subsequence chosen below. [Finite-prime Kátai estimate](../../near-windows/complete-adjacent/verification/MixedMoments.md#deficiency-at-the-lower-row)

It remains to average the following finite list of unmarked pairs: a smooth test times another smooth test, or a smooth test times a fixed medium-bin prime count. The zero mode of the medium candidate is constant on each of the finitely many reciprocal bands retained above. All single-row unmarked tests have their ordinary one-row limiting means on the given progression.

## Common-scale selection for the unmarked pairs

Freeze all prime cutoffs at a large auxiliary $H$. Apply Tao–Teräväinen's Theorem 3.1(i), (3.4), with $W=M$, the fixed residue condition $n\equiv0\bmod M$, and the desired distinct shifts $-i,-i'$. Use $g_1=S_H$. Their §3.7 verifies (3.1) uniformly over $H^{0.4}\le N\le H$ and all moduli and residues with $\delta_N=\rho(2\log N/\log H)$ and $\mathcal L$ a fixed positive power of $\log H$. Condition (3.2) holds because the indicated small primes are below $\sqrt H$. For $g_2$ take $S_H$, or interpolate a fixed-bin count using finitely many bounded completely multiplicative $z^{\Omega_A}$ with $0<z\le1$. On the scales used here $\Omega_A$ is uniformly bounded in terms of $D$. The interpolation follows by invertibility of the Vandermonde matrix, and multiplicity versus distinct-base counting costs $o(1)$ by prime squares. The theorem permits arbitrary bounded multiplicative $g_2$, with no equidistribution hypothesis on that slot. [Tao and Teräväinen, *Quantitative correlations and some problems on prime factors of consecutive integers*, Theorem 3.1 and §3.7](https://arxiv.org/html/2512.01739v2#S3)

Fix $0<\eta<1/4$ and an integer $K\ge1$. The finite list of tests has a union $\mathcal E_H\subset[\sqrt H,H]$ of exceptional dyadic scales with $\int_{\mathcal E_H} dt/t=O_{h,D}((\log H)\mathcal L^{-c})$. Take $H$ large enough that $2^{-K}H^{1-\eta}\ge\sqrt H$ and the union $\bigcup_{i=1}^K 2^i\mathcal E_H$ has logarithmic measure less than $\eta\log H$. There exists a real $Y\in[H^{1-\eta},H]$ outside this union. Then **every** dyad $(N,2N]$ with $N=Y/2^i$, $1\le i\le K$, is good for **every** test and shift pair. Formula (3.4) bounds the error on each dyad after progression normalization by $O(\mathcal L^{-c})$.

For fixed $K,\eta$ and these dyads, $|\log N/\log H-1|\le\eta+K\log2/\log H$. Thus $\delta_N=\rho(2)+O(\eta)+o_K(1)$. The mean of the second frozen slot along the same progression is within $O_{D,M}(\eta)+o_{D,M,K,\eta}(1)$ of its usual one-site limiting mean. To see this, change the bin scale to $N$ and apply ordinary fixed-progression one-row convergence there. Each test changes only at finitely many exponent endpoints $c>0$; the affected prime reciprocal mass is $O_D(\eta)+o_{K,\eta}(1)$ by Mertens between the powers of $H^{1-\eta}/2^K$ and $H$. For a prime $p\le2N+O(1)$ the normalized progression contribution is $O_M(1/p)$, and larger primes do not divide these rows. The same estimate replaces both frozen cutoffs by the physical scale $Y$. Constants in the coefficient of $\eta$ only involve the finite family of bins, the two test bounds and $M$, once $H$ is large for fixed $K,\eta$.

Weight the dyad estimates by their lengths and sum. The lower portion $(0,Y/2^K]$ has relative size at most $2^{-K}+O_M(1/Y)$, and every observable used is bounded in terms of $h,D$. Replacing $Y$ by $M\lfloor Y/M\rfloor$ changes the raw count by $O_{D,h,M}(1)$ for frozen tests. When also changing thresholds, the endpoint strips have $o(1)$ normalized mass by the same argument. Consequently for the common integer $T=\lfloor Y/M\rfloor$ the absolute discrepancy of each unmarked pair from the product of the limiting means is at most
$$
 C_{D,h,M}(\eta+2^{-K})+o_{D,h,M,K,\eta}(1)
 \qquad(H\to\infty).
$$
For any target error, first choose $K$ large, then $\eta$ small, then arbitrarily large $H$. Sending the target errors to zero gives a sequence $T\to\infty$. All the unrestricted all-scale single-row and centered medium estimates above hold along this same sequence.

The giant/giant limit is $\lambda_{\rm g}^2$. Each of the two orientations of medium/giant has limit $\lambda_{\rm m}\lambda_{\rm g}$. Together with the medium/medium term this gives $\lambda_D^2$ at each pair of distinct rows. Summing over pairs and adding the pure-row terms proves the second-moment formula. For $h=2,D=2$, the sum of failure indicators is at most two, so every higher binomial moment vanishes for both the reference and the actual progression. At those parameters the full requested one-sided comparison follows for all fixed $M>2$. A separate modification of the consecutive joint Dickman proof gives all-scale convergence for adjacent arguments. [Adjacent rows on arbitrary fixed residue classes](FixedResidueJointBins.md)
