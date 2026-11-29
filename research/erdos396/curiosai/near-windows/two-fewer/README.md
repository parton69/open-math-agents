# Two fewer missing primes in a fixed pattern of shifts

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Fix any 60 distinct nonnegative integers $h_1,\ldots,h_{60}$. On a set of ordinary lower natural density greater than $1.77\cdot10^{-12}$, the quotient of $\prod_i(n-h_i)$ by its greatest common divisor with $\binom{2n}{n}$ is squarefree and has at most **58** prime divisors. Analogous bounds for 64, 70 and 90 shifts are given below. The choice of shifts is independent of $n$, and the constants do not depend on that choice.

Write $S$ for the sum over the $H$ integers $n-h_i$ of the counts of distinct primes at which each fails to divide its own central binomial coefficient. The exact primewise transfer at large primes and the density-zero estimates for fixed primes and repeated large primes imply that the missing divisor has exactly $S$ prime factors and is squarefree away from a set of density zero. Thus it suffices to prove $S\le H-2$ on positive ordinary lower density. [Signed transfer and proof](../../dilated/README.md) · [Prime-power and moment tails](../MomentTails.md)

## A quadratic polynomial in prime statistics

Normalize prime sizes by $x=\log p/\log X$ on $X<n\le2X$. The mark $M$ is the indicator that a selected prime is deficient at its own row. Its conditional mean on $(1/(j+1),1/j)$ is $w=2^{1-j}$. Use $d\pi=dx/x$, $d=27/20$ and $f=M-dx$. Split the support at $1/8$ into $I_B=(1/8,1/4]$ and $I_S=(1/256,1/8]$. Let $T_i$ be the sum of $f$ over all primes in band $i$ on the $H$ rows minus $H\int_{I_i}Ef\,d\pi$. Define
$$Z=(T_S^2-\sum_{\mathrm{small}} f^2)/2,\quad Q=q_0+q_1 T_B+q_2 T_S+q_3 Z.$$
The square $Q^2$ includes at most four selected primes. In every monomial the sum of their exponents is at most $1/2$. For example, two large primes cost at most $1/2$, and a large prime and two small ones also cost at most $1/2$.

For a specified finite tuple of such tags the unmarked and marked factorial measures are those of independent marked Poisson measures on the separate rows, restricted to the allowed simplex. Each point has intensity $d\pi$ and the stated Bernoulli mark. This is a factorial-moment identity through the prescribed order. On adding the full count at a distinguished row, a selected tag already at that row contributes its own mark. The expected count of **distinct additional** deficient primes there, divided by the original tag intensity, is
$$\lambda+\log(1-s),\qquad \lambda=\int_0^1 w(x)\,d\pi(x),$$
where $s$ is the sum of selected exponents in just that row. To see this, the additional deficient prime up to size $1/2$ fits in the affine simplex since the existing total is at most $1/2$. A prime above $1/2$ is unmarked and always deficient. Its conditional probability is $\log(2(1-s))$ by the multiple-tag, single smooth-observation law at threshold $1/2$. Their sum is the formula above. Use the limiting lower cutoff and uniform first moment for the extra prime. Fixed small shifts cannot share a large tag, and coincident tags on a single row contribute a single mark with the product of their weights. [Mixed smooth-observation theorem](../integer-scales/SeveralTags.md) · [Affine marked simplex](../../medium-sieve/README.md)

## Reproducing the mixed moments

Use a formal series in left variables $t_B,t_S$ and right variables $u_B,u_S$. On each side retain exponents $(0,0),(1,0),(0,1),(0,2)$. These four coefficients in $\exp(-H\int Eg)\prod(1+g)$ are precisely $1,T_B,T_S,Z$, where $g=t_i f$ in band $i$. Let $h=u_i f$ in that band and put $v=g+h+gh$. The matrix of ordinary expectations is the coefficient array of
$$G=\exp(H\int E(gh)\,d\pi).$$
This follows by expanding the pointwise product and integrating the distinct tagged terms. Inserting the count $S$ gives the array $H G(\lambda+O)$. To compute $O$, a coincident marked prime gives $\int E(Mv)\,d\pi$. For distinct tags on the distinguished row, the extra logarithm in the preceding formula gives its finite differences. At order $r$, integrate
$$\frac1{r!}\sum_{J\subseteq\{1,\ldots,r\}}(-1)^{r-|J|}\log(1-\sum_{j\in J}x_j)\prod_{i=1}^r Ev(x_i)\,d\pi(x_i).$$
Tags on other rows have factored into $G$. This expansion follows by multiplying the ordinary factorial-measure series by its normalizing exponential $\exp(-\int Ev)$ on the distinguished row. The $r=0$ term is zero. Terms beyond $r=4$ vanish in the truncated polynomial ring.

For direct arithmetic put $A_j=\int Ev(x)x^j\,d\pi$ and $P_0=1$. The coefficient of $z^j/j!$ in $\exp(\sum_{l\ge1}A_lz^l/l!)$ obeys
$$P_j=\sum_{i=1}^j\binom{j-1}{i-1}A_iP_{j-i}.$$
Using the Taylor series of $\log(1-s)$ in the preceding finite differences,
$$O=\int E(Mv)\,d\pi-\sum_{j\ge1}P_j/j.$$
Every surviving total size is at most $1/2$. After degree $D$ the sum of absolute coefficient errors is at most
$$\frac{2^{-D}}{D+1}\sum_{r=1}^4 30^r/r!.$$
Indeed the scalar remainder is bounded by $2^{-D}/(D+1)$, the finite difference has $2^r$ terms, and $\int\|Ev\|_1\,d\pi\le 3\log64<15$ because $|f|\le1$. The verifier takes $D=34$, encloses every integral by outward rational rounding on a $2^{-240}$ grid, and propagates the remainder through the matrix product. All integer arithmetic uses Python's standard library. [Exact certificate](certify.py)

## Signed bounds

For the four rows of the following table, the rational program bounds $E[(H-1-S)Q^2]$ from below. On $S\le H-2$, one has $|T_i|\le3H+o(1)$ and $\sum_{\mathrm{small}} f^2\le3H+o(1)$. Indeed $\sum x\le H+o(1)$, $\sum M\le S$, and $-d/4\le\int_{I_i}Ef\,d\pi\le0$. The displayed coefficients have absolute value at most one, so $|Q|\le6H^2+o(1)$. The signed summand is nonpositive for $S\ge H-1$. Division by $36(H-1)H^4$ gives the density column. The estimates on all dyadic intervals imply the ordinary lower density by summation.

| $H$ | $(q_0,q_1,q_2,q_3)$ | Signed lower bound | Maximum missing | Lower ordinary density |
|---|---|---:|---:|---:|
| 60 | $(1,-43/100,-3/5,1/2)$ | 0.0488868 | 58 | $1.77\cdot10^{-12}$ |
| 64 | $(1,-21/50,-29/50,47/100)$ | 0.0557411 | 62 | $1.46\cdot10^{-12}$ |
| 70 | $(1,-2/5,-11/20,3/7)$ | 0.0569205 | 68 | $9.54\cdot10^{-13}$ |
| 90 | $(1,-9/25,-49/100,1/3)$ | 0.0063004 | 88 | $2.99\cdot10^{-14}$ |
