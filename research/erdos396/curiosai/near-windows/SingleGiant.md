# An adjacent full product with at most one giant obstruction

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

Write $R_2=n(n-1)/\gcd(n(n-1),\binom{2n}{n})$. On a set of **ordinary lower natural density at least $0.009384747983624$**, $R_2$ is either $1$ or a single prime $p>\sqrt{2n}$. On such endpoints all prime-power demands below that threshold are paid in full. A remaining $p$ occurs once in exactly one factor and has binomial valuation zero. This does not decide how often both factors are completely paid.

For $m=n$ and $m'=n-1$ call a prime medium when $p\le\sqrt m$ and a prime giant when $p>\sqrt m$. Let $M$ count deficient medium primes of $m$ at its own binomial coefficient, and $L$ indicate a giant divisor. Use primes on symbols for the second site. Fixed-ratio strips near the square root have vanishing density, including primes between $\sqrt{m}$ and $\sqrt{2n}$. The arithmetic transfer in the near-windows proof identifies the two site counts with the original product off a vanishing-density set. We prove the lower bound for $M=M'=0$, $L+L'\le1$.

Put $\mu=\lambda-\log2$ as in the companion. First work with medium marks truncated to compact bands away from small exponents and reciprocal edges. The omitted failure probability tends to zero as the bands exhaust. The limiting first moment tends to $\mu$ and the second binomial moment to $\mu^2/2$, since products of any two medium primes lie in the one-site simplex up to its null boundary. The limsup of the third binomial moment is at most the previously enclosed $T_3\le0.002349025266966$. Third-order inclusion–exclusion gives a one-site limiting lower bound $1-\mu+\mu^2/2-T_3$ for the probability that $M=0$.

The two-site medium cross moment tends to $\mu^2$ on exhaustion, by the two-site marked simplex. For nonnegative integers $x,y$,
$$xy\le4\mathbf1_{x>0,y>0}+\frac12\big((x^2-4)_++(y^2-4)_+\big),\qquad
(x^2-4)_+\le5\binom{x}{3}.$$
The first inequality is immediate if either integer is zero; otherwise use $2xy\le x^2+y^2$. For the second check $x\le3$ directly and note that $5x(x-1)(x-2)/6-(x^2-4)$ is positive and increasing from $x=4$. Applying these to the truncated counts and restoring omissions only in the probabilities gives
$$\liminf\Pr(M=M'=0)\ge1-2\mu+\mu^2-2T_3+(\mu^2-5T_3)/4.$$

Now suppose the first site has a giant and a prime $p$ in the band $m^{1/3}<p\le\sqrt m$. At most one such $p$ is possible in the presence of a giant. Denote this **unmarked** event by $U$. Its limiting probability is
$$t=\int_{1/3}^{1/2}\frac{\log(2(1-\alpha))}{\alpha}\,d\alpha,$$
by the one-site prime-product simplex. At its medium prime only the second base-$p$ level can carry off the negligible band edges. Consequently as a one-site limiting probability exactly $t/2$ of endpoints have $U$ and pay this medium prime: the giant and medium prime belong to the same-site simplex and the one digit has uniform Haar law. The published joint **unmarked** bin-count law for consecutive integers gives $\Pr(U,L')\to t\log2$. Subtracting the *entire* one-site probability of $U$ with that prime paid leaves at least $t(\log2-1/2)$ of endpoints where both giants occur and a bad medium prime is already present. Therefore
$$\limsup\Pr(M=M'=0,L=L'=1)\le (\log2)^2-t(\log2-1/2).$$
Subtract this from the previous lower bound. This uses unmarked independence solely for finite unions of factor-count bins at adjacent integers, and uses no independence of three marked primes across sites. [OpenAI, joint prime-bin law, §11.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) [One-site and two-site moment bounds and transfer](README.md)

The rational verifier `single_giant.py` uses a lower Darboux sum of mesh $1/1200$ for $t$. The integrand is positive and decreasing on the specified interval. It gives $t\ge0.064660276191515$, a lower bound $0.477348811861208$ for both medium-clean sites and a double-giant correction of at least $0.012488950040618$. The final bound follows after subtracting $(\log2)^2$ with outward rounding. Dyadic decomposition supplies lower natural density.
