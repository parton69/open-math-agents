# Near-complete consecutive products at positive ordinary density

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

The centered carry estimates against the opposite prime profile extend the fixed-window result to eight terms. They also give positive ordinary lower density for adjacent pairs with the first term fully paid and at most one missing prime, of size at most n^(1/8). [Centered carry moments and applications](Katai.md) · [Limitation of arguments using single-site information alone](ProfileBarrier.md)

The seven-term result gives a lower ordinary density of 0.000003254266975 for at most six missing prime factors. For every fixed ε>0, a positive proportion of adjacent pairs have one term completely paid and a complete missing divisor at most n^ε. The second assertion also holds at any fixed lag and fixed positive common multiplicity. [Seven-term bound and improved shorter windows](Seven.md) · [Arbitrarily small logarithmic deficit](SmallRemainder.md)

Let $B(n)=\binom{2n}{n}$, $W_H(n)=n!/(n-H)!$, and define the actual missing divisor $R_H(n)=W_H(n)/\gcd(W_H(n),B(n))$. At $H=2,3,4$, the lower ordinary natural density of endpoints for which $R_H(n)$ is a squarefree product of at most $H-1$ primes has the following certified lower bounds. The empty product is allowed.

| Consecutive length $H$ | Upper bound on number of missing primes | Lower natural density |
|---|---|---|
| 2 | 1 | 0.008134751374071 |
| 3 | 2 | 0.001874573306600 |
| 4 | 3 | 0.000075207126408 |

This concerns the entire missing divisor, with no omitted prime range. In particular at a positive proportion of adjacent endpoints $n(n-1)$ divides $B(n)$ after removing at most a single prime. The complete two-term divisibility condition has since been proved on a set of ordinary lower density greater than $2^{-63}$, also within each fixed residue class. [Complete pair](complete-adjacent/verification/README.md) · [Fixed residue classes](../registered-progress/bonferroni/FixedResidueJointBins.md)

The argument uses the published ordinary joint unmarked prime-bin law at **consecutive** integers, the one-site Ford–Konyagin density and our marked prime-product simplex computation. The fixed progression connecting (n) and (n-H) to two consecutive integers is essential for the ordinary-density assertion. [OpenAI, *The joint Dickman law for consecutive integers*, §1.2 and §11](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) [Ford and Konyagin](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf) [Marked simplex theorem](../medium-sieve/README.md)

## One-site input on fixed progressions

Let $C(n)=\#\{p:v_p(n)>v_p(B(n))\}$. Its zero-density statistic has limiting probability $g=\Pr(C=0)$, the governor density of Ford and Konyagin. Its mean tends to
$$\lambda=\int_0^1w(\alpha)\frac{d\alpha}{\alpha}=1.015667845736877\ldots,
\qquad w(\alpha)=2^{1-\lfloor1/\alpha\rfloor}.$$
Both limits, and the limit $d=\Pr(C\ge2)$, are identical on every fixed residue class modulo every fixed integer. For clarity, all means below are on a dyadic interval $X<n\le2X$, potentially conditioned on such a residue.

Here are details for the residue-class assertion. Restrict first to primes with $\alpha=\log_Xp\ge a>0$ and trim reciprocal endpoints of the exponent bands. These exclude all primes dividing the modulus for large $X$. For $k$ distinct primes dividing the same integer $n$, their product $P$ is at most $2X$, and there are at most $2/a$ participating primes. Terms with $X<P\le2X$ lie in an exponent strip of width $O(1/\log X)$ at $\sum\alpha=1$; their normalized contribution is at most $2/P$ and their total harmonic mass tends to zero. On the remaining simplex the fixed congruence changes the CRT step from $P$ to $mP$ for a fixed modulus $m$. After conditioning on the class, the zero-mode weight remains $1/P$ and the nonzero frequencies are simply multiplied by the fixed factor $m$. All estimates in the marked simplex proof therefore persist. The bounded count on these bands has the identical limiting distribution on every class by finite inclusion–exclusion. At each fixed prime the valuation demand is tight and the number of available carries diverges in probability, also after a restriction of fixed positive density. The full small-prime expected count tends to zero as $a\downarrow0$, by the square-tail and complete-digit estimates of the two-prime paper, multiplied by the harmless fixed modulus in an upper bound on a class. Restoring the reciprocal strips costs arbitrarily little by their harmonic measure. Hence $C$ has the claimed class-invariant distribution and first moment. In particular $g$ is the same as the known all-integer density. Our exact finite Volterra certificate gives $g\ge125527394897/1099511627776$. [Complete-digit bounds](../deficit/MarkedPrimes.md) [Certified governor density](../dilated/governor_constant.py)

For $C_a$ truncated to these bands, $(C_a-2)_+\le\binom{C_a}{3}$. Its limiting third binomial moment is the marked simplex integral restricted to the corresponding bands and is at most
$$T_3=\frac16\int_{\alpha+\beta+\gamma\le1}\prod_{t\in\{\alpha,\beta,\gamma\}}w(t)\frac{dt}{t}.$$
Since $\mathbb E|C-C_a|$ tends to zero with the removed bands, the identity $\mathbb E C=\Pr(C\ge1)+\Pr(C\ge2)+\mathbb E(C-2)_+$ gives $d\ge\lambda-1+g-T_3$. This argument controls the omitted tail in the first moment alone.

## Lower variation between two fixed-lag sites

Fix $H\ge2$ and condition on $n=Hm$. The two ends $n$ and $n-H$ dilate $m$ and $m-1$. Their one-site distributions are as above. Write $G=\{C=0\}$ and $D_2=\{C\ge2\}$, and use a prime on either symbol for the analogous event at $n-H$. All primes beyond the square root of a term are called giant; there is at most one. Outside a set of vanishing density one can ignore the fixed-ratio strip up to $\sqrt{2n}$, so any giant prime implies failure at its own term. The probability $s$ of no giant tends to $1-\log2$ on each class.

For a first improvement on the unmarked bound $\Pr(GG')\le s^2+o(1)$, let $U$ mean that the term has two prime factors with exponents in $(1/3,1/2]$. Such a term is square-root-smooth (up to a vanishing endpoint strip in translating the scale) and has exactly two primes in this band. Its limiting probability is
$$a=\frac12\log^2(3/2).$$
Indeed all such prime pairs fit in the one-site simplex up to its null boundary. At each of these two primes there is exactly one nontrivial carry digit, and the joint one-site simplex calculation gives $\Pr(G\cap U)\le a/4+o(1)$. On the complementary event with both terms smooth and the first outside $U$, the full joint **unmarked** bin-count law for consecutive $m,m-1$ yields limiting probability $(s-a)s$. Multiplying both terms by fixed $H$ changes none of their macroscopic prime-bin counts away from null strip boundaries. Equivalently use a grid with mesh a multiple of $1/6$ in the denominator, whose bin count events include $U$ and smoothness. Thus
$$\limsup\Pr(GG')\le s^2-(s-1/4)a=:u_G.$$

To control overlaps of $D_2$, let $L$ denote the event of a giant prime and $M_a$ the count of marked deficient primes in a compact trimmed subset of $(a,1/2)$ at the given site. These counts are bounded for fixed $a$. The omission probability of a deficient nongiant prime can be made arbitrarily small by exhausting $(0,1/2)$, as in the preceding one-site proof. The mixed medium-prime moment at the two ends tends to the square of the trimmed intensity: every prime pair is in the simplex, and fixed-step CRT permits the class $n\equiv0\bmod H$. The two end terms cannot share such a prime. In the exhaustion limit the squared intensity tends to $\mu^2$, where $\mu=\lambda-\log2$.

The one-site probability of $D_2\cap L$ is at most
$$v=\int_0^{1/2}w(\alpha)\log(2(1-\alpha))\frac{d\alpha}{\alpha}.$$
Indeed it requires a bad medium prime as well as the giant. After trimming, count their pairs by the one-site simplex with $1/2<\beta\le1-\alpha$, then restore the negligible omission probability. At simultaneous $D_2,D_2'$ off the omission set the medium counts at the sites are at least $1+\mathbf1_{L^c}$ and $1+\mathbf1_{(L')^c}$. Their product is at least $3-\mathbf1_L-\mathbf1_{L'}$. Consequently
$$\limsup\Pr(D_2 D_2')\le(\mu^2+2v)/3=:u_D.$$
Here it suffices to take the second moment on the truncated bands before exhausting; no global uniform integrability of the product of small-prime counts is assumed.

For stationary marginals, writing $(C-C')_+=\sum_{j\ge1}\mathbf1_{C\ge j>C'}$ and retaining $j=1,2$ now yields
$$\liminf\mathbb E[(C(n)-C(n-H))_+\mid n\equiv0\pmod H]\ge g-u_G+d-u_D=:\mathcal V.$$
For $j=1$ this uses $\Pr(C>0,C'=0)=\Pr(C'=0)-\Pr(GG')$. The second threshold similarly gives $d-\Pr(D_2D_2')$.

## Consecutive windows and numerical bounds

Put $V_n=\sum_{i=0}^{H-1}C(n-i)-H$. Then $C(n)-C(n-H)=V_n-V_{n-1}$. Since $V_n\ge-H$, the elementary pointwise inequality $(x-y)_+\le x+x_-+y_-$ gives, on the same class $n\equiv0\pmod H$,
$$\mathbb E(C(n)-C(n-H))_+
\le H(\lambda-1)+o(1)+H\big(\Pr(V_n<0)+\Pr(V_{n-1}<0)\big).$$
The probabilities on the right sample two distinct residue classes modulo $H$. Their sum is at most $H$ times the unconditional endpoint probability of $V_n<0$, up to $o(1)$. Thus the lower ordinary density of $\sum_{i<H} C(n-i)\le H-1$ is at least
$$(\mathcal V-H(\lambda-1))/H^2.$$
The estimates are dyadic, and dyadic decomposition gives lower natural density. The same argument for a fixed step $d_0\ge1$ restricts the outside end terms to adjacent multiples of $H d_0$, giving the displayed lower bound divided by $d_0$ for the corresponding $d_0$-spaced windows.

For fixed $H$, on a set of density one the actual missing divisor $R_H(n)$ is squarefree and has $\sum_{i<H}C(n-i)$ distinct prime factors. In detail, remove failures at the finitely many primes up to $Y>2H$, whose full window tests hold almost everywhere. For larger $p$, no prime divides two window terms, and its available valuation at the endpoint agrees with that at its divisible term by the signed central-binomial transfer. The probability that any prime $p>Y$ squares into any term is $O_H(1/Y)+o(1)$ by a sum over square multiples. Let $Y\to\infty$. This proves the full arithmetic conclusion.

The verifier uses rational lower and upper bounds for all logarithms and for $m_1(t)$. To bound $T_3$ it partitions the first two exponents into cells of length $1/600$, replacing the third cumulative mass by its value at the largest allowed cutoff from the cell's lower boundaries. To bound $v$ it uses cells of length $1/1200$, taking the decreasing log weight at the left boundary. These give
$$T_3\le0.002349025266966,\quad v\le0.080427954027996,\quad
u_G\le0.089485295498171,\quad u_D\le0.088291829174055,\quad
\mathcal V\ge0.063874696970042.$$
The resulting numerator is strictly positive through $H=4$. Run `python3 certify.py`; the only additional dependency is the companion's standard-library rational log encloser.

The log mass of the factors at the second site bounds the contribution from exponent pairs beyond the prime-product simplex. This improves the two-term lower bound to 0.017566756639295 and extends the result to lengths five and six. For adjacent factors, on lower density at least 0.009384747983624, the only possible missing divisor above one is a single prime larger than the square root of twice the endpoint. The full normalized logarithmic deficits at two distinct fixed shifts also have limiting covariance zero. [Exterior bound](Exterior.md), [adjacent giant-prime obstruction](SingleGiant.md) and [fixed-lag covariance](LogCovariance.md).

The [factorial-square comparison](factorial-comparison/README.md) yields a positive lower density for the two-factor case of Erdős 727 and sharp local error exponents. The [second-moment certificate](two-fewer/README.md) saves two deficient primes for patterns of 60, 64, 70 and 90 shifts. For 18 consecutive square-smooth entries, the [progression reduction](eighteen-progressions/SmoothProgressionReduction.md) isolates a discrepancy problem for starts modulo their common difference.
