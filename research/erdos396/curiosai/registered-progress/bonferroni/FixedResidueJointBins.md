# Consecutive unmarked prime profiles in a fixed residue class

Fix a modulus $D\ge1$ and any class $b\bmod D$. On the ordinary average over $n\equiv b\bmod D$, the two unmarked positive-exponent prime-bin vectors at **$n,n+1$** have the product of their ordinary one-site limiting laws. This holds for any fixed finite rational exponent partition. To see this, retain the amplifier of Proposition 2.2 of *The joint Dickman law for consecutive integers* and partition its first coefficient sum before taking its square. The argument below uses the cited preprint as a theorem with proof and specifies the changes to that proof, using its notation for $A,K,B,T,c,j,x,\rho_0,\varphi,\psi$. Here $D$ remains fixed throughout. [OpenAI, *The joint Dickman law for consecutive integers*, pinned PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf)

## Lower energy after partitioning the amplifier

Replace the first bin character $g_x(n)$ by $\widetilde g_x(n)=1_{\{n\equiv b\bmod D\}}g_x(n)$ in the assumed offending correlation, leaving the second character and its centered function $F_x(n+1)$ unchanged. Section 2.6 extracts a nonzero profinite profile for the resulting bounded mixed sequence if its mean fails to converge to zero. The weak-measure domination used there and the proof of (4.7) apply to any such bounded mixed profile. Indeed no prime dividing the modulus of any fixed cylinder belongs to the amplifier primes for large $B$, so the nonnegative divisor amplifier still has the same limiting positive mean independent of that cylinder. Equation (4.8) gives $\liminf_B\lim_x |I_{1,x}|/B\ge d_0\beta_*>0$.

All amplifier coefficients $a$ are units modulo $D$ once $P_0$ exceeds its prime divisors. At fixed $B$ their list is finite and $g_x(am)=g_x(m)$ holds as in (4.9) for sufficiently large $x$. Split the first coefficient sum into its $\varphi(D)$ classes $\ell\in(\mathbb Z/D\mathbb Z)^\times$. In group $\ell$ the whole first label becomes $1_{\{\ell m\equiv b\bmod D\}}g_x(m)$, independent of that coefficient. Write $U_{\ell,c,m}$ for the inner sum of (4.9) restricted to $a\equiv\ell\bmod D$ and $v_{c,m}$ for its nonnegative outer weights. Their total on the original support is $V_{B,x}$ of Proposition 4.5. Therefore
$$
 |I_{1,x}|^2\le\varphi(D)V_{B,x}\sum_\ell I_{2,x}^{(\ell)},\qquad
 I_{2,x}^{(\ell)}=\sum_{c,m}v_{c,m}|U_{\ell,c,m}|^2 .
$$
This follows by bounding the square of the sum of the $\ell$-group contributions by $\varphi(D)$ times their squared moduli and applying Cauchy–Schwarz in $(c,m)$ to each group. The indicator outside the inner sum is bounded by one, so it costs no additional factor. Since the source proves $V_{B,x}=O(B/T)$ in iterated upper limit, (4.8) gives a strictly positive lower bound for the iterated lower limit of $\sum_\ell I_{2,x}^{(\ell)}/(BT)$. Its size can depend on the fixed $D$.

## Sum the energies before estimating the kernel

Keep the **sum over all unit classes** in the lower bound. On expanding its squares, the two inner coefficients $a,a'$ carry the single factor
$$
 \sum_{\ell\bmod D}^{*}1_{\{a\equiv\ell\bmod D\}}1_{\{a'\equiv\ell\bmod D\}}
   =1_{\{a\equiv a'\bmod D\}}.
$$
The equality uses that all allowed coefficients are $D$-units. The diagonal is exactly the original diagonal and satisfies the original negligible bound in Proposition 4.5. In every original off-diagonal tuple $c\mid am+1$ and $c\mid a'm+1$, giving a nonzero signed lag $j=(a-a')/c$ as in §5.1. The weight $A(c)$ is supported on rough integers, so $(c,D)=1$ for all sufficiently large $B$. Thus $a\equiv a'\bmod D$ is equivalent to $D\mid j$ **for each summand**. This remains valid when $b$ is nonunit because the first-site indicator has already been removed by Cauchy–Schwarz.

The exact reindexing (5.1) now yields the original arithmetic kernel $K_j$ multiplied by the fixed lag mask $H_D(j)=1_{\{D\mid j\}}$. The kernel at every allowed multiple of $D$ retains all its original candidates and weights. The small-lag and boundary truncations used for (5.4) cost at most the same absolute majorants, by (5.3) and $0\le H_D\le1$. After block averaging the mask is $1_{\{i\equiv k\bmod D\}}$, where $i,k$ are the block indices in the source's (5.4).

The integral, root coupling, sampling, and major-arc estimates of §§5–9 can be applied to the original kernels before applying this mask. In fact, for every real matrix $E$ and the normalized cut norm (5.5),
$$
 \|(1_{\{i\equiv k\bmod D\}}E_{ik})_{ik}\|_\square\le\|E\|_\square.
$$
To prove this, attach independent uniform signs $\sigma_r$ to the residue classes. For fixed cut signs $\epsilon_i,\delta_k$, the restricted bilinear form is the expectation of the unrestricted form at the signs $\epsilon_i\sigma_{i\bmod D},\delta_k\sigma_{k\bmod D}$. Take absolute values and then maximize. This inequality holds pointwise for every realization of a sampled matrix, including for cut tests chosen after sampling. In particular Proposition 5.3 and Proposition 9.1 bound the Haar expected cut norm of the difference of the original arithmetic kernel and its original finite-feature matrix evaluated at the site types. The mask can be applied to this difference by the contraction, with the same bound. Equation (5.6) transfers this real error estimate to the complex centered labels. Hence all arithmetic, regularity-cutoff and sampling errors on the right of (10.6) retain their original constants. The finite-feature matrix itself is simply the source's (8.17) multiplied entrywise by $H_D(k-i)$, so its lag factor is $H_D(j)S(j)$.

## The final period and order of limits

Let $S_P$ be the approximant of Lemma 10.2 with period $D_P=\prod_{p\le P}p$. Then $H_D S_P$ has period $D'=\operatorname{lcm}(D,D_P)$, and
$$
 \sup_{T\ge1}\frac1T\sum_{j=1}^T |H_D(j)S(j)-H_D(j)S_P(j)|
 \le\sup_{T\ge1}\frac1T\sum_{j=1}^T|S(j)-S_P(j)|.
$$
The bound tends to zero as $P\to\infty$. Since $H_D S\le S$ pointwise, (10.3) controls the row sums for replacing both features by their approximants. At fixed $P$ the boundary cost for the lag blocks remains $O_{P,D}(\delta)+o(1)$ because $H_DS_P$ is bounded. On a fully allowed pair of blocks, and for indices $i,k$ in fixed classes $r,r'\bmod D'$, the lag factor is the fixed scalar $H_D(r'-r)S_P(r'-r)$. Splitting the two block sums into those classes gives exactly the centered short averages in (10.4), with modulus $D'$. Lemma 2.3 covers every fixed modulus. Here $P,D'$, the number of blocks, and the list of monomials are fixed before $B\to\infty$, and the class-restricted sums keep the same denominator, the full block length. Cauchy–Schwarz in the origin variable and the finite sum over residues give vanishing of the masked main energy as in Proposition 10.3.

For the constants, (4.8) and Proposition 4.5 give a lower bound for the sum of the group energies normalized by $BT$. One may take any
$$
 0<\kappa<\frac{(d_0\beta_*)^2}{\varphi(D)C_4},
$$
where $C_4$ bounds $\limsup_x V_{B,x}/(B/T)$ for every sufficiently large $B$. By the cut-norm contraction and the nonnegative truncation majorants, the coefficient of the error $e^{-c_3C_*}$ in (10.6) remains independent of the later choices $\eta,C_6$. First choose $C_*$, then $\eta,C_6$, then the coarse-approximation tolerances, exactly as in the original contradiction with the smaller fixed target $\kappa$. This gives a strictly smaller upper bound than the lower bound for the **same aggregate energy**. Adding back the centered mean and using the fixed-progression one-row law in Lemma 2.1 gives
$$
 \frac{D}{x}\sum_{\substack{n<x\\n\equiv b\bmod D}}g_x(n)f_x(n+1)
 \longrightarrow \mu_g\mu_f .
$$
Finite Fourier inversion as in §11.1 proves the asserted independence along every ordinary large scale. Dyadic averaging follows by the one-site strip estimate when comparing the scales $x$ and $2x$.

In the registered $D_{\rm cutoff}=2,\ h=2$ case, the two consecutive giant indicators equal complements of square-root smoothness outside a vanishing prime strip. This fixed-residue law therefore yields the full ordinary limit of their product, $(\log 2)^2$, on every fixed progression in the comparison. The independent subsequential proof using Tao–Teräväinen Theorem 3.1 remains available for its required arbitrarily large scales and for any fixed pair of distinct shifts.

For fixed $D_{\rm cutoff}>2$, use the full finite-bin conclusion above for a giant indicator against the unmarked, Haar-averaged medium prime counts on the neighbor. The medium/medium simplex and the digit-centering estimate already hold on all scales in fixed progressions. This gives the ordinary full-sequence limit of the second factorial moment for adjacent rows at every fixed cutoff. Larger moment orders for this cutoff require additional mixed estimates. [Decomposition of the second factorial moment](BonferroniReference.md#the-second-moment-on-every-fixed-progression)


## An optional check on a single coefficient class

The aggregate proof above suffices. The restricted major-arc factor for an individual coefficient class can also be checked without a new Ramanujan-sum evaluation. On $D\mid j$ let $d=jq$ and $\mathcal H=\{t\bmod d:(t,q)=1\}$. For a unit class $\ell\bmod D$ define
$$
 C_\ell(t)=\varphi(d)^{-1}\sum_{\substack{r\bmod d\\(r,d)=1\\r\equiv\ell\bmod D}}e(tr/d).
$$
Translation by $q$ permutes $\mathcal H$. If $r,s$ belong to different classes modulo $D$, $j\nmid r-s$ since $D\mid j$. Consequently
$$
 \sum_{t\in\mathcal H} e(t(r-s)/d)
 =e((r-s)/j)\sum_{t\in\mathcal H} e(t(r-s)/d)=0 .
$$
Thus the vectors $(C_\ell(t))_{t\in\mathcal H}$ for distinct $\ell$ are orthogonal. Their squared norms add to the unfiltered energy. Their norms are equal because units modulo $d$ map onto units modulo $D$, and multiplication by any lifted unit permutes $\mathcal H$. Each energy is exactly $1/\varphi(D)$ of the unfiltered energy for every $q\ge1$, including when all vanish. The sum over $\ell$ in the main proof recovers the unfiltered value at every allowed lag.

## Complete adjacent divisibility in every fixed residue class

For every fixed $b\bmod D$, the relative ordinary lower density of $n$ with $n(n-1)\mid\binom{2n}n$ among $n\equiv b\bmod D$ is at least $11662837554483019/10^{35}>2^{-63}$. Indeed use the four dyadic weighted terms of the adjacent proof and normalize the progression average by $D/X$. The fixed-residue bin law just proved factors their unmarked terms. All one-row unmarked limits stay the same by the fixed-progression marginal in Lemma 2.1 of the cited paper, including finite-bin smoothness-weighted terms. One can therefore evaluate their cofactor integrals in the unrestricted marginal.

For the lower-row centered mark, put $1_{\{n\equiv b\bmod D\}}$ into the bounded marked summand during the finite-prime averaging argument. The off-diagonal imposes $ru\equiv su\equiv b\bmod D$ and each admissible class in $u$ is covered by the affine simplex estimate. For the shared upper prime $q$ put the indicator $1_{\{qu\equiv b\bmod D\}}$ into $F(q,u)$ before applying Cauchy–Schwarz in $(q,v)$. The off-diagonal then sets $t=qv$ and imposes $rt\equiv st\equiv b\bmod D$. The allowed residue classes of $t$ depend only on the fixed $b,D,r,s$, even though the common prime $q$ varies. On writing $t=Dv'+a$ in each class, the nonzero shared frequency $(r-s)k$ at $q\mid t$ remains nonzero in the affine simplex. The fixed-cutoff and small-prime errors in the progression are bounded by $D$ times the unconditional errors. Thus all four limiting means in the adjacent sieve keep their values. With tag band $(13/160,1/12]$, the certified adjacent quadrature gives the displayed rational bound in each fixed progression. For the parametrization $n=Dt+b$, $0\le b<D$, the physical dyad starts at $DX$ and the average divides by $X$ progression indices. The kernel checks that deduction from the four restricted moments. [Quantitative progression endpoint](ProgressionDensity.lean) · [Sharp quadrature](../../near-windows/complete-adjacent/verification/Quadrature.md) [Four dyadic moments and the sieve deduction](../../near-windows/complete-adjacent/verification/MixedMoments.md)
