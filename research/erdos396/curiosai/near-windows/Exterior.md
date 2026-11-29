# Log-mass balance beyond the marked prime-product simplex

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

For $H=2,3,4,5,6$ the lower ordinary natural density on which the full missing divisor $R_H(n)=n^{\underline H}/\gcd(n^{\underline H},\binom{2n}{n})$ is a squarefree product of at most $H-1$ primes is at least, respectively,
$$0.017566756639295,\quad0.006066575646700,\quad0.002433208442714,\quad0.000930539573861,\quad0.000210990100268.$$
The new ingredient constrains a carry mark at one medium prime and a giant unmarked prime at a neighboring site even when the product of their sizes exceeds the endpoint. We use positivity, the deterministic identity for the total logarithmic mass of prime factors, and the ordinary unmarked joint bin law for consecutive integers. The two sites in the actual application are $n=Hm$ and $n-H=H(m-1)$. The fixed multiplier does not change their limiting unmarked bin-count laws. The one-site mark law, all fixed-modulus assertions and the transfer to the original missing divisor are proved in the companion. [Near-complete consecutive windows](README.md) [OpenAI, *The joint Dickman law for consecutive integers*, §1.2 and §11.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)

## The exterior constraint

Write $\alpha=\log p/\log X$ and $\beta=\log q/\log X$. A medium prime has exponent in $(0,1/2)$ and a giant has exponent in $(1/2,1]$. Endpoint and fixed-ratio band strips are harmless in the ensuing limits. First restrict the first exponent to $\alpha\ge a>0$. Count pairs $p\mid n$, $q\mid n-H$ with $p$ a marked bad medium prime and $q$ an unmarked giant. Divide counts by the number of sampled endpoints $n\equiv0\pmod H$ in $(X,2X]$. Every subsequential limiting pair measure has a density
$$u(\alpha,\beta)\,\frac{d\alpha}{\alpha}\frac{d\beta}{\beta},\qquad 0\le u\le1.$$
Indeed unmarked bin-count independence at the two consecutive undilated sites bounds the marked pair mass above on every rectangle by the product harmonic measure. Bin counts are bounded for fixed lower exponent. Rectangles at arbitrary fixed positive exponents are recovered by grid approximation and Mertens. Removing prime powers at such exponents has vanishing probability and bounded cost. The marked simplex law at these two sites gives $u=w(\alpha)$ for $\alpha+\beta<1$, where $w(\alpha)=2^{1-\lfloor1/\alpha\rfloor}$.

There is a separate constraint almost everywhere in the first exponent:
$$\int_{1-\alpha}^1u(\alpha,\beta)\,d\beta=w(\alpha)\alpha.$$
To see it, multiply the marked medium-prime counting measure in a fixed first-site compact band by the second site's total prime log mass $\sum_{q^e\parallel n-H}e\log q/\log X=1+o(1)$. The count is bounded on that first band. The contribution from second-site $q\le X^\varepsilon$ is $O_a(\varepsilon)+o(1)$ by counting divisibility by prime powers (the fixed modulus only costs a constant). For all larger medium second-site primes the mixed moment with logarithmic weight is exactly the product prediction from the two-prime simplex, since both exponents are below $1/2$. The prime-power corrections on these compact bands vanish in mean. Thus for a.e. first exponent the complementary giant contribution has $\int_{1/2}^1u(\alpha,\beta)d\beta=w(\alpha)/2$. Subtract the already determined part $\beta<1-\alpha$. Reversing the two ends gives the identical constraint for the reversed marked pair measure. These arguments concern subsequential limits, so no convergence of the full exterior pair density is asserted.

For fixed $\alpha$ this bounded density has specified Lebesgue mass $w(\alpha)\alpha$ on $[1-\alpha,1]$. Its unweighted prime-pair intensity integrates it against the decreasing weight $1/\beta$. Filling the leftmost interval of the specified length maximizes that integral. This proves the conditional upper bound $\log(1+w(\alpha)\alpha/(1-\alpha))$; filling the rightmost interval gives the analogous lower bound $-\log(1-w(\alpha)\alpha)$. The argument is just integration of a monotone function against a measure dominated by Lebesgue measure.

## Variation of the actual missing-prime count

Let $C$ be the one-site count in the companion, $\lambda=\int_0^1w(\alpha)d\alpha/\alpha$, and $\mu=\lambda-\log2$. Temporarily truncate all medium primes to compact bands, keeping the giant indicator $L$. Write $C_a=L+M_a$ for this bounded count. Exhausting the medium bands makes $\mathbb E|C-C_a|$ arbitrarily small. Its one-site second moment tends, in this exhaustion after the endpoint limit, to
$$\lambda+\mu^2+2v,\qquad
v=\int_0^{1/2}w(\alpha)\log(2(1-\alpha))\frac{d\alpha}{\alpha}.$$
Here the diagonal contributes $\lambda$, both medium primes fit into the simplex and give $\mu^2$, no two giants occur, and the ordered giant-medium contributions give $2v$. The notation means the limit of the truncated moments and does not require a bound on the untruncated second moment.

In the cross moment at the two dilated consecutive sites, the medium-medium part tends to $\mu^2$ and the giant-giant part tends to $(\log2)^2$. Each of the two mixed parts has upper limiting value no larger than $v+T$, where
$$T=\int_0^{1/2}\log(1+w(\alpha)\alpha/(1-\alpha))\frac{d\alpha}{\alpha}.$$
Thus the lower limit of half the square variation of the truncated counts, after exhausting the bands, is at least $q=\lambda-(\log2)^2-2T$. To pass from square to absolute variation use, for nonnegative integers $z,z'$,
$$2|z-z'|\ge (z-z')^2-3\binom z3-3\binom{z'}3.$$
For $d=|z-z'|\le2$ this follows from $2d\ge d^2$. For $d\ge3$, $d(d-2)\le3\binom d3$ and $d\le\max(z,z')$. The one-site third binomial moment on the truncated bands is at most $T_3\le0.002349025266966$ by the companion calculation. The marginal laws are stationary under the translation by $H$ on the class. Restoring the omitted bands **only in the absolute variation**, by the first-moment tail bound, yields
$$\liminf\mathbb E[(C(n)-C(n-H))_+\mid n\equiv0\pmod H]\ge q/2-3T_3/2.$$
No untruncated mixed square or cube integrability is needed here.

For numerical verification note that $x\mapsto\log(1+wx/(1-x))/x$ is increasing for fixed $0\le w\le1$: its power series is $\sum_{j\ge1}(1-(1-w)^j)x^{j-1}/j$ with nonnegative coefficients. The weight $w(x)$ is nondecreasing and at the upper end of a reciprocal band takes its left-limit value. Right-endpoint upper sums on a grid of spacing $1/2400$ therefore bound $T$ by $0.162481159977948$. The very small bands use $\log(1+y)\le y$. Exact rational outward rounding in `exterior.py` gives $q\ge0.210252511862776$ and positive variation at least $0.101602718030939$. Inserting this last number in the companion bound $[\mathcal V-H(\lambda-1)]/H^2$ gives the stated densities. Run `python3 exterior.py` from this directory to reproduce all constants.
