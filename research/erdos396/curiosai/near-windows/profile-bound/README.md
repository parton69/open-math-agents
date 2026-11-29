# Nine consecutive factors, and a quantitative bound for two

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Put $B(n)=\binom{2n}{n}$ and $R_H(n)=n(n-1)\cdots(n-H+1)/\gcd(n(n-1)\cdots(n-H+1),B(n))$. The endpoints for which $R_9(n)$ is squarefree with at most eight prime factors have lower ordinary natural density greater than $0.00005535$. The endpoints for which $R_2(n)$ is one or a single prime have lower ordinary natural density greater than $0.07720$. The estimates apply to the full valuations in the divisibility problem.

## The finite prime profiles

Take a dyadic interval with reference size $X$. Write $C(m)$ for the number of prime bases at which $m$ fails to divide $B(m)$. Fixed prime exceptions and repeated deficient bases have vanishing density. For a simple divisor with normalized logarithm $\alpha=\log p/\log X$, the single-site failure mark has probability $w(\alpha)=2^{1-\lfloor1/\alpha\rfloor}$, away from the reciprocal boundaries. Conditional on the one-site prime sizes the marks at distinct prime bases have the product torus law. For finitely many bins bounded away from 0, all assertions concern bounded statistics. The small-size exhaustion for the full unbounded count is proved separately. [Marked prime simplex](../../medium-sieve/README.md) [Uniform moment exhaustion](../MomentTails.md)

Restrict to $\alpha>1/9$. The eight coordinates record failed primes in $(1/9,1/4]$, failed and paid primes separately in each of $(1/4,1/3]$ and $(1/3,1/2]$, and the unmarked primes in $(1/2,2/3]$, $(2/3,3/4]$, and $(3/4,1]$. Each giant prime fails except for a vanishing boundary strip. Lower endpoints give exactly 128 candidate nonnegative integer vectors $s$ with $\sum_i s_i\inf I_i<1$. The hyperplane of equality has zero limiting harmonic mass, even for $X<m\le 2X$. Omitting the good primes below $1/4$ leaves the number of failures on these bins unchanged. Write $c(s)$ for this truncated number, and $U(s)$ for the giant bin and the two totals in the middle bins.

The first marginal on either side of the pair is described by all its factorial moments. For each listed multi-index $r$ set $M_r=\mathbb E\prod_i {s_i\choose r_i}$. Its formula is the integral over the simplex $\sum\alpha_{ij}\le1$ of $\prod_{ij} w_i(\alpha_{ij})\,d\alpha_{ij}/\alpha_{ij}$ divided by $\prod_i r_i!$. Use $w$, $1-w$, or $1$ according to the coordinate. Product binomial inversion then gives every one-site mean. [Single-site carry analysis of Ford and Konyagin](https://arxiv.org/abs/1909.03903)

## The exact two-row constraints

Use the rows $hm,h(m-1)$ for fixed $h$, including $h=1$. The limiting unmarked profiles of the consecutive underlying arguments are independent. Multiplication by fixed $h$ preserves bins on exhausting their boundary strips. Symmetrize the two-row measure, since both costs below are symmetric, and use each constraint in both orientations. On the finite state space each joint subsequential limit has the stated marginals. The following products have expectation equal to the product of the two single-site means.

1. Any two indicators of unmarked profiles $U$.
2. Two factorial monomials in the eight counts when the total upper exponent cost on both sides is at most one, by the distinct-prime affine simplex. Terms in which both rows use the same large prime are absent at fixed nonzero lag.
3. A factorial monomial with cost $s\le1/2$ against an arbitrary indicator of the opposite unmarked profile.
4. A factorial monomial of cost $s$ against an opposite monomial of cost $b$ times the indicator of its unmarked profile, whenever $2s+b\le1$.

The upper exponent cost is the sum of the upper ends for the selected tuple entries. The last identity uses Cauchy–Schwarz over the labelled opposite tuple and the residual integer. Its off-diagonal has one copy of the opposite tuple and two copies of the first-side tuple. The proof includes the boundary argument and the equality case. [One-sided Kátai theorem](../Katai.md) [Peeled marked-tuple theorem](../PeeledKatai.md) [Independent diagonal audit](../integer-scales/PeeledAudit.md) [Joint Dickman law, §11.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)

For each of the two costs $g(s,t)=|c(s)-c(t)|/2$ and $g(s,t)=1_{c(s)+c(t)\le1}$, the supplied integer coefficients $y_\ell$ and functions $a_\ell,b_\ell$ of the above types satisfy, on **every one of the 8,256 unordered pairs**,

$$\sum_\ell y_\ell[a_\ell(s)b_\ell(t)+a_\ell(t)b_\ell(s)]\le2Dg(s,t)+e,$$

with $D=10^8$ and $e=2,9$ respectively. Site indicators have constant opposite factor. Integrating gives the rigorous lower bound $D^{-1}\sum y_\ell (\mathbb E a_\ell)(\mathbb E b_\ell)-e/(2D)$. The solver supplies only candidate integers. The integer replay checks the inequalities without calling the solver and bounds the single-site expectations by binomial inversion with outward rounding. The full state space includes the rare states absent from finite simulations.

## Two independent rational integrations

For a mesh $1/N$ containing all reciprocal cutoffs, replace an interval cell $((k-1)/N,k/N]$ by the right endpoint with weight $w_i/k$ for a lower integral and by the left endpoint with weight $w_i/(k-1)$ for an upper integral. Admit tuples whose sum of chosen endpoint indices is at most $N$. These estimates bound both the true harmonic masses and the simplex boundary in the indicated direction.

The first implementation computes the coefficients $C_r[t]$ of the product of the single-prime polynomials, divided by the factorials. Differentiate the product and multiply by $z$. This gives $t C_r[t]=\sum_{i:r_i>0}\sum_{q} w_i(q) C_{r-e_i}[t-q]$. Integer prefix sums evaluate constant-weight bands, rounding outwards at each coefficient. For the second implementation round each single-prime harmonic cell weight directly to units of $10^{-11}$, multiply the integer polynomials, discard degrees beyond $N$, then divide by the factorials. Base-$2^{336}$ packing represents the convolution exactly because the sum of all its nonnegative coefficients is below a single digit. The two implementations agree within their independently computed intervals for all 128 factorial moments.

On the mesh $N=252000$ the lower bounds on the truncated pair statistics are respectively $0.1462503738488642$ and $0.0787179550724426$. Mesh $50400$ and integer polynomial multiplication independently give $0.1455040125405032$ for the variation and certify the qualitative nine-term result. The global small-mark expectation per row is bounded by $\tau=\int_0^{1/9} w(\alpha)d\alpha/\alpha\le0.000755735075581$. Restoring these marks loses at most $\tau$ in half the absolute difference and at most $2\tau$ in the probability of at most one failure. This uses the triangle inequality and, for the indicator, a union bound for either missing a mark.

The mean of the full count is $\lambda\le1.015667845736878$. Define $V_n=\sum_{i=0}^{H-1}C(n-i)-H$ and restrict to $n=Hm$. Then $V_n-V_{n-1}=C(n)-C(n-H)$, with equal limiting means at the two ends. From $(x-y)_+\le x+x_-+y_-$, and $V_n\ge-H$, the lower natural density of $V_n<0$ is at least $(\mathbb E|C(n)-C(n-H)|/2-H(\lambda-1))/H^2$, using a liminf for the first term. The two negative-part terms sample different residue classes, and every single-site mean is unchanged on these classes. Insert $H=9$. For $H=2$ use the second cost directly on the physical adjacent pair. For fixed $H$ the deficient prime bases are simple and disjoint across the window outside a set of density zero; the central-binomial valuations transfer from each term to the endpoint. These facts identify the deficient count with the full squarefree missing divisor. [Sliding-window and valuation proof](../README.md)

## Reproducing the bounds

From this directory, run each command below. The first two check every dual inequality, the exact rational means and the density bounds using Python's standard library. The remaining commands regenerate both grids and run Lean on the finite certificates. The fine grid uses NumPy. The independent coarse grid can use system GMP for faster exact multiplication.

```sh
python3 verify_dual.py
python3 verify_dual.py --grid 50400
python3 grid_moments.py 252000
python3 independent_boxes.py --grid 50400
python3 lean/replay.py /path/to/formal-conjectures
```

The Lean project used commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. The ordinary kernel checks both orders of all 8,256 pairs, including the diagonal. It recomputes both biased coefficient polynomials and reverse columns from the original integer prices and feature vectors. It checks the extracted scalar-product digit against both costs. A separate general theorem identifies a carry-free product digit with its coefficient convolution. The two table theorems use only `propext` and `Quot.sound`. The analytic density deductions use the mathematical arguments above. The files `verification.txt` and `SHA256SUMS` record the verified arithmetic and its sources.

To reconstruct the Lean fixture, run the two commands below for each target, then run the generator. The independent standard-library checker evaluates the abstract feature tags and their admissibility directly.

```sh
python3 variation_certificate.py verify --peeled --target variation --export
python3 variation_certificate.py verify --peeled --target near --export
python3 lean/make_packed.py
sha256sum -c SHA256SUMS
```
