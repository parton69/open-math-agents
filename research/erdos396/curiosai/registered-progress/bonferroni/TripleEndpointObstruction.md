# The third signed moment at the square-root cutoff

Let $h=3$, $D=2$, $M>3$, and $X=MT$. Write $G_i=1_{P^+(Mt-i)>\sqrt X}$, $1\le i\le3$, and $S_i=1-G_i$. In a single row the giant-prime failure indicator differs from $G_i$ only on a set of $o_M(T)$ sample points, since a prime above $\sqrt{2X}$ gives no cofactor carry and the omitted strip has reciprocal mass $o(1)$. All factorial moments of order $j\ge4$ vanish. Write $p=\log 2$ and $s=1-p$. The first two comparison moments match their independent references along a common sequence of scales; every individual pair does too. Write $t$ for a subsequential limit of $T^{-1}\sum G_1G_2G_3$ along these scales. Inclusion-exclusion gives
$$
 \lim T^{-1}\sum S_1S_2S_3=1-3p+3p^2-t=s^3+p^3-t.
$$
Thus the requested odd sign $t\le p^3$ on a pair-independent subsequence is equivalent there to a lower bound of $s^3$ for the smooth triple. [First and second moments](SecondMomentProgressions.md)

For a single exchangeable triple of pairwise-independent Bernoulli$(p)$ bits, the masses in each of the classes 111, 110, 100 and 000 are $t$, $p^2-t$, $p-2p^2+t$, and $1-3p+3p^2-t$, respectively, with the same mass at each permutation of a class. These formulas in fact apply without assuming exchangeability, since the three one- and two-coordinate probabilities agree. The sharp permitted interval at this $p$ is
$$
 2p^2-p\ \le\ t\ \le\ 1-3p+3p^2=p^3+s^3.
$$
The upper endpoint has zero smooth-triple probability.

## A joint-profile obstruction compatible with all affine index samples

In the following stochastic construction the comparison fails even if one assumes exact laws for every one-row and two-row profile and exact independence of the giant triples with prime exponents summing to more than two. This is an obstruction to a deduction from those data. It makes no prediction about integers.

Let $\mu$ be the limiting one-row largest-prime exponent law, or the full one-row prime profile with this marginal. Let $C$ be the class with largest exponent at most $1/2$ and $B$ the class with largest exponent in $(1/2,2/3)$. Both have positive mass, respectively $s$ and $b=\log(4/3)$. Put $\nu=\mu(\cdot\mid C)-\mu(\cdot\mid B)$. For $x$ uniform on the circle, let
$$
 g(x)=\cos(2\pi x)-\cos(4\pi x),\qquad
 \mu_x=\mu+\epsilon g(x)\nu,\qquad 0<2\epsilon<\min(s,b).
$$
Each $\mu_x$ is a probability measure. Let $U,V$ be independent Haar circle variables. Conditional on $(U,V)$, sample the profile at each integer $n$ independently from $\mu_{U+nV}$. Its one-row law is $\mu$. Given distinct $n,m$, the pair of circle phases is Haar on the two-torus, since the corresponding integer linear map has nonzero determinant and is surjective. The two-row profile law is exactly $\mu\otimes\mu$ at all distinct indices. Reindexing the process by $n\mapsto kn+a$ with integer $k\ne0$ preserves all joint laws, since $(U+aV,kV)$ is also Haar. In particular fixed-step short averages of any centered one-row test go to zero in $L^2$ by pairwise orthogonality.

At consecutive indices $0,1,2$, all the linear and quadratic perturbation terms in the joint law vanish by the same one- and two-index argument. The remaining cubic coefficient is
$$
 \int_{\mathbb T^2}g(x)g(x+y)g(x+2y)\,dx\,dy
 =\sum_r\widehat g(r)^2\widehat g(-2r)=-1/4 .
$$
The only nonzero terms are $r=\pm1$. Thus the triple law is exactly $\mu^{\otimes3}-\epsilon^3\nu^{\otimes3}/4$. It gives smooth-triple probability $s^3-\epsilon^3/4$ and giant-triple probability $p^3+\epsilon^3/4$. Nevertheless the restriction of the triple law to giant profiles with largest-exponent sum greater than two **is exactly the independent restriction**, since every such triple has an exponent greater than $2/3$, whereas $\nu$ vanishes above $2/3$. The sign defect among the giant triples is entirely supported on $B^3$.

The model's affine-index invariance is a distributional symmetry. For an actual multiplicatively stable set, the original indicator at $n$ must also agree with the indicator at $dn$ outside a density-zero set for each fixed $d$. That stronger pointwise arithmetic property is not asserted here. The example illustrates a specific limitation of a prospective ergodic proof. The centered one-row observable has zero autocorrelations at all nonzero fixed lags, yet conditioning on the random slope $V$ gives a nonconstant irrational rotation component with a nonzero three-term arithmetic-progression statistic. A conclusion about the Kronecker factor on each ergodic component therefore requires more information.

## Bounds in the literature

Tao and Teräväinen's Theorem 1.8 gives positive lower density of a triple for weakly stable sets uniformly distributed in short intervals when their three densities sum to more than one. For three square-root-smooth events the sum is $3(1-\log2)<1$. Their Theorem 2.2 and §3.2 describe the correspondence and the subsequent componentwise Kronecker reduction. For a single common smoothness exponent $\alpha\in[1/2,1]$ the density is $1+\log\alpha$, so the theorem's strict threshold is $\alpha>e^{-2/3}>1/2$. Its positive lower bound has a different magnitude from the cubed independent probability requested here. [Tao and Teräväinen, Theorems 1.8 and 2.2](https://arxiv.org/pdf/1904.05096)

McNamara constructed stable sets without consecutive triples, including an example of density $1/2$. This rules out a deduction of positive smooth-triple density using stability and positive single-site density alone. The work does not assert these sets have the two-row prime-profile laws of the present arithmetic sequence. Balog and Wooley supply infinite strings of consecutive smooth integers for arbitrarily small fixed smoothness exponents via sparse constructions. [McNamara, Theorems 1.6 and 1.7](https://arxiv.org/html/2312.08544v2#S1) [Balog and Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

Yang's Proposition 3.1 bounds the near-equality of the exponents of two neighboring giants when the central prime has exponent very near one. The companion note gives the related unconditional third-order rectangular estimate, including the fixed-modulus factors. Yang's later work proves positive density of an alternating ordering pattern for five largest prime factors. These ordering estimates do not quantify the all-smooth triple at the fixed square-root threshold. [Yang, Proposition 3.1](https://arxiv.org/html/2610.23280v1#S3) [Yang, five-term ordering pattern](https://arxiv.org/html/2611.25495v1) [Fixed-progression sieve](TripleGiantBoxes.md)

The eight-outcome Bernoulli example, its three pair marginals, and the sharp upper bound on the triple intersection have Lean proofs, including the case $p=\log2$. [Finite probability table](BernoulliObstruction.lean) · [Kernel transcript](bernoulli-verification.txt)
