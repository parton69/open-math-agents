# Positive lower density for complete adjacent divisibility

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Put $B(n)=\binom{2n}{n}$. The integers $n$ for which

$$n(n-1)\mid B(n)$$

have ordinary lower natural density greater than $2^{-78}$. The same set can require $n$ to be $n^{1/13}$-smooth and $n-1$ to be $(n-1)^{1/3}$-smooth. A second proof yields a bound greater than $2^{-204}$ and uses only the one-sided conditional carry moment. A logarithmic version of this second argument yields positive ordinary lower density using the 2018 binary correlation theorem in place of the 2026 ordinary joint Dickman law.

The divisibility statement extends to any fixed gap $h\ge1$, with lower density greater than $2^{-78}/h$ for $n(n-h)\mid B(n)$. For every fixed $A\ge1$ both $n^A(n-h)\mid B(n)$ and $n(n-h)^A\mid B(n)$ occur on sets of positive ordinary lower density, with bounds depending on $A,h$. The latter assertions describe two possibly different sets.

## An unmarked weight at the lower integer

Work on $X<n\le2X$, put $m=n-1$, and write $S_u(k)$ for the event $P^+(k)\le X^{1/u}$. Let $C(k)$ count the primes $p\mid k$ with $v_p(k)>v_p(B(k))$. Write $C_{\le c}(k)$ for its restriction to $p\le X^c$. Set

$$
I=(2/25,83/1000],\qquad
W(m)=\binom{\#\{p\mid m:\log p/\log X\in I\}}{2},\qquad
M=\frac12\left(\log\frac{83}{80}\right)^2.
$$

We use unordered pairs of distinct primes. For all sufficiently large $X$, at most twelve primes in this bin divide $m$, since thirteen such primes have product exceeding $X^{26/25}$. Hence $0\le W\le66$. The prime divisor simplex gives $\mathbb EW\to M$, and the inequality $\log(1+t)\ge t/(1+t)$ gives $M\ge\frac12(3/83)^2$.

For consecutive integers the limiting finite vectors of unmarked large-prime counts at the two sites are independent. Thus

$$
\lim_{X\to\infty}\mathbb E[W(m)1_{S_3(m)}1_{S_v(n)}]
=\rho(v)\frac12\iint_{I^2}
\rho\big(3(1-x-y)\big)\frac{dx\,dy}{xy}
\ge\rho(v)M\rho(63/25).
$$

Indeed $W(m)1_{S_3(m)}$ depends only on the count in $I$ and on absence of a prime above $X^{1/3}$. In the one-site integral peel the tagged pair $p,q$ and apply the uniform compact Dickman limit to the cofactor of size $X/(pq)$ with smooth cutoff $X^{1/3}$. Equivalently this is the tagged-prime formula for the Poisson–Dirichlet prime sizes. The variation of $X/(pq)$ over a dyad has no effect on the exponent ratio limit. Both tags lie below $X^{1/3}$ and $3(1-x-y)\le3(1-4/25)=63/25$. The preprint's counts with multiplicity agree with distinct-base counts here outside a set of density tending to zero. [OpenAI, *The joint Dickman law for consecutive integers*, Proposition 2.2 and §11.1, pinned PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf) [Hildebrand and Tenenbaum, compact Dickman asymptotics](https://www.numdam.org/item/JTNB_1993__5_2_411_0.pdf)

## The conditional cost of a bad prime at the lower integer

Let $w(x)=2^{1-\lfloor1/x\rfloor}$ on the open reciprocal bands, and set $\mu_3=\int_0^{1/3}w(x)\,dx/x$. A simple positive-exponent prime of size $x$ fails to divide the binomial coefficient with this Haar probability. Conditional on its prime sizes at a single site, distinct selected primes have independent digit vectors. For fixed cutoffs the number of tags in any one integer is bounded. An unbounded lower tail of genuine deficient prime counts can be discarded in first moment by the one-row tail bounds; multiplying it by $W$ costs at most $66$ times that first moment. [Ford and Konyagin, §§3–5](https://arxiv.org/abs/1909.03903v2) [Uniform first-moment exhaustion](../MomentTails.md)

At a fixed positive lower cutoff, expand $W(m)C_{\le1/3}(m)$ into terms with the bad prime distinct from both weight primes and terms with it equal to one of them. In the former case the three selected primes have combined exponent at most $166/1000+1/3<1/2$. Their limiting Haar-weighted one-site factorial moment is $M\mu_3$ after exhausting the lower cutoff. The diagonal cases use the original two weight primes. For every $x\in I$ one has $\lfloor 1/x\rfloor=12$, so there are two diagonal contributions of size $M2^{-11}$. The positive-exponent square exceptions cost $o(1)$ for every fixed cutoff. Therefore, for every fixed $v>1$,

$$
\lim_{X\to\infty}\mathbb E[W(m)C_{\le1/3}(m)1_{S_v(n)}]
=\rho(v)M\left(\mu_3+2^{-10}\right).
$$

Here the arithmetic input beyond a single-site law is the half-budget conditional carry moment. Its proof subtracts the Haar mean of each tagged digit test. For distinct fixed dilation primes $r,s$, the Kátai off-diagonal evaluates the centered statistic on $rt-1$ and $st-1$. These affine forms have no common large prime, since their gcd divides $r-s$. All selected divisors of the two tuples have total exponent less than one. The affine CRT simplex therefore gives independent Haar coordinates at these primes, killing the nonzero frequencies. The Kátai divisor-averaging inequality now gives cancellation against the varying bounded completely multiplicative smooth test $1_{S_v(t)}$. The zero digit mode factors by the ordinary joint unmarked law. The affine CRT simplex is proved by geometric summation on the product progression and an integer-variable higher-derivative bound on the exceptional resonant tuples. [Full half-budget argument](../Katai.md) [Affine prime-product simplex](../../medium-sieve/README.md) [Bourgain, Sarnak and Ziegler, Theorem 2](https://arxiv.org/abs/1110.0992v1) [Arias de Reyna, equation (2)](https://arxiv.org/html/2407.02094v1)

## Paying the upper integer

On $S_v(n)$ for integral $v\ge2$, the conditional one-site mean of $C(n)$ is at most

$$e_v=(v+1)2^{1-v}.$$

Indeed for each admissible size $x$ in reciprocal band $j\ge v$ the ratio $w(x)/x$ is at most $(j+1)2^{1-j}\le e_v$, while the prime sizes sum to one. The one-site marked law and the tail exhaustion transfer this to the full count. Write $\theta_v=\lim\mathbb E[1_{S_v(n)}C(n)]\le\rho(v)e_v$. The peeled conditional moment gives

$$\lim\mathbb E[W(m)1_{S_v(n)}C(n)]=M\theta_v.$$

To apply it, replace $C(n)$ by $C_{\le1/v}(n)$ on $S_v(n)$, first with a fixed positive lower cutoff. At $m$ select the two primes of $W$ with combined size at most $166/1000$. At $n$ select one deficient prime of size at most $1/v$ and retain the full unmarked smoothness test. The required inequality $2(166/1000)+1/v<1$ holds at both values of $v$ used below. The shared upper prime is kept once in the Kátai off-diagonal, with dilated digit phases $rV$ and $sV$. One-row first-moment exhaustion restores the discarded lower tail. [Peeled marked-tuple proof](../PeeledKatai.md) [Common-tuple and diagonal audit](../integer-scales/PeeledAudit.md)

For a pointwise lower bound on the $W$-weighted mass of the two fully paid smooth terms, use

$$
W(m)1_{S_v(n)}
\big(1_{S_3(m)}-C_{\le1/3}(m)-C(n)\big).
$$

If both smooth rows are paid this expression is at most $W$. In every other case it is nonpositive: on $S_3(m)$ every deficient prime of $m$ lies below its cutoff. Combining the previous three estimates and dividing by $66$ proves a dyadic lower density at least

$$
\frac{\rho(v)M}{66}\big(\rho(63/25)-\mu_3-2^{-10}-e_v\big).
$$

For $v=13$ the exact rational bounds give $\rho(63/25)>0.12559996140545$, $\mu_3<0.11978811112285$, $\rho(13)>2.7161131499984\cdot10^{-16}$, and $e_{13}=14/4096$. The resulting ordinary lower density is greater than $3.8100\cdot10^{-24}>2^{-78}$. The verifier uses lower Riemann sums for $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$, upper atanh-series estimates for each band logarithm, and an explicit geometric remainder. Its arithmetic is rational. The grid size $5000$ contains $63/25$ exactly. [Rational certificate](adjacent_pair.py)

The pointwise inequality, strict budget inequalities and outward-rounded rational deduction of $2^{-78}$ have additionally been checked in Lean. [Lean arithmetic and pointwise certificate](AdjacentWeightCertificate.lean)

There is a direct alternative that uses no peeled calculation. Bound $W(m)1_{S_v(n)}C(n)$ by $66\,1_{S_v(n)}C(n)$ and take $v=32$. This gives lower density at least

$$
\rho(32)\left(\frac{M}{66}\big(\rho(63/25)-\mu_3-2^{-10}\big)-e_{32}\right)>2^{-204}.
$$

The exact certificate verifies this inequality independently. Both dyadic estimates imply the same lower ordinary density by decomposing an initial interval into dyads. Replacing the fixed $X$-cutoffs by the powers of the physical rows costs vanishing one-site boundary strips.

For $p>2$ dividing $n-1$, the valuations of $B(n-1)$ and $B(n)$ agree. The ratio is $B(n)/B(n-1)=2(2n-1)/n$, whose numerator and denominator are prime to such $p$. The prime $2$ causes no exception in this adjacent case: when $2\mid n-1$, $n$ is odd and $v_2(B(n))=v_2(B(n-1))+1$. The two neighboring integers are coprime. Thus paying both at their own binomial coefficients implies $n(n-1)\mid B(n)$ exactly.

## The moving-logarithmic variant

The preceding proof with $v=32$ needs the ordinary joint unmarked law only for unmarked functions of finitely many prime-size-bin counts. All such factorizations hold in moving logarithmic averages by Teräväinen's Theorem 1.4. At scale $x$ use the real completely multiplicative first test $1_{P^+\le x^{1/v}}$, with limiting ordinary mean $\rho(v)$. Definition 1.1 requires its distribution in each fixed residue class. The uniform statement (4.5) there, applied with zero large factors, gives exactly this for smoothness tests. Each required second-label bin function is a linear combination of products $\prod z_i^{\Omega_{I_i}}$ for finitely many real $0<z_i\le1$, by finite Vandermonde interpolation in its bounded count vector. The mask $1_{S_3}$ either enters as its own multiplicative factor or is included as the zero-count test on the top bin. The sign of the shift is fixed and nonzero. The theorem allows any $\omega(x)\to\infty$ with $\omega(x)\le\log(3x)$. [J. Teräväinen, *On binary correlations of multiplicative functions*, Definition 1.1, Theorem 1.4 and (4.5), Forum Math. Sigma 6 (2018), e10](https://arxiv.org/pdf/1710.01195v2)

Finite-bin boundaries can be read at the local integer instead of $x$, because $x/\omega(x)\le n\le x$ and $\log\omega(x)/\log x\to0$. Dyadic summation or partial summation of the vanishing one-site boundary masses justifies the replacement in the normalized harmonic averages. For the nonconstant digit modes the ordinary centered dyadic sums against the smooth test are $o(X)$ by Kátai. To use partial summation at the moving endpoint, take all cutoffs in the local integer first; the negligible dyadic boundary strips then give a single sequence with ordinary partial sums $o(x)$. Abel summation gives $o(1)$ on each permitted moving logarithmic average. Uniform one-site first moments also restore the small prime tails there.

It follows that the good set has a normalized harmonic mass bounded below by the positive $v=32$ constant on every such interval. If its ordinary counting function satisfied $A(x_i)/x_i\to0$, choose $\omega(x_i)=\min(\log(3x_i),\sqrt{x_i/\max(1,A(x_i))})$ and extend this to some allowed $\omega\to\infty$. The weighted good mass there is at most $\omega(x_i)A(x_i)/(x_i\log\omega(x_i))\to0$. This contradiction gives strictly positive ordinary lower density without the 2026 joint Dickman preprint.

## Fixed lags and larger demands at the smooth anchor

For lag $h$ restrict endpoints to $n=ht$ and $n-h=h(t-1)$. In the average over consecutive underlying arguments $t,t-1$, multiplication by fixed $h$ changes no positive-exponent prime bins after trimming boundary strips. At a prime selected at the physical row $h(t-1)$ its digit vector is $hV$ modulo one, which preserves Haar probability. The same factor remains nonzero in both the centered and peeled Kátai frequencies. Thus the preceding proofs apply with the same constants in the $t$-average. On moving back to all physical endpoints the density costs $1/h$. For $p>2h$ dividing $n-h$, Legendre's formula transfers every binomial valuation from $B(n-h)$ to $B(n)$. Each residue of $n-h$ and $2(n-h)$ modulo any $p^k$ is a multiple of $p$, and adding $h$ or $2h$ cannot cross the next multiple of $p^k$. There is no overlap of such primes between the two factors. Demands at the finitely many primes $p\le2h$ are tight in probability on the progression, whereas $v_p(B(n))$ diverges in probability there. This gives the stated density bound for the full product.

For a prescribed exponent $A$ at the smooth anchor, replace its loss by the count $C_A(n)$ of deficient bases for $n^A$. On $S_v$ the conditional expectation is $O_A(v^A2^{-v})$, by the corresponding binomial digit tail. Keep the positive constant $\frac{M}{66}(\rho(63/25)-\mu_3-2^{-10})$ at the other site, and choose $v$ so the anchor loss is smaller. This uses the direct proof without the peeled lemma. The reverse orientation uses affine forms $r t+1,s t+1$ and the same estimates. [Full-power tails and fixed-multiple transfer](../SmallRemainder.md)
