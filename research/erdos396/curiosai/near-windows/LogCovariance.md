# Fixed-lag covariance of the full logarithmic missing divisor

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

For fixed positive $A$ let $D_A(m)=\log(m^A/\gcd(m^A,\binom{2m}{m}))/\log m$. Under a uniform $X<n\le2X$, for any distinct fixed shifts $i,k$ and positive fixed powers $A,B$,
$$\operatorname{Cov}(D_A(n-i),D_B(n-k))\to0.$$
This holds on every fixed residue class and does not use a joint unmarked Dickman theorem. For the full descending product put $D_{H,A}(n)=\log(W_H(n)^A/\gcd(W_H(n)^A,\binom{2n}{n}))/\log n$. At fixed length $H$,
$$\operatorname{Var}(D_{H,A})\longrightarrow H\int_0^{1/2}\alpha\,\mathbb E[\min(A,C_j)^2]\,d\alpha,\qquad
j=\lfloor1/\alpha\rfloor,\quad C_j\sim\mathrm{Bin}(j-1,1/2).$$

Indeed the paid log mass $A-D_A$ is, up to an $o(1)$ mean-square error after cutoffs, the sum over medium primes dividing $m$ of $\alpha\min(A,C_p(m))$, with $\alpha=\log p/\log X$ and $C_p(m)$ the actual number of bound-eligible carries at that prime. Giant primes have no paid mass outside the vanishing transition strip at the square root. The total expected log mass from primes at most $X^a$, with full multiplicities, is $O_A(a)+o(1)$ by counting prime-power multiples. On a compact band above that cutoff the square errors and reciprocal-edge strips can be made arbitrarily small. All log masses in question are uniformly bounded by $A+o(1)$, upgrading these first-moment comparisons to mean-square comparisons.

For two different sites, all distinct medium prime exponents sum to at most 1, so the two-site marked simplex theorem gives the product of the one-site means for their cross moment. A medium prime cannot belong to both sites once bounded away from zero exponent. This proves the covariance assertion on exhaustion of the bands. On the same site the distinct-prime part similarly cancels the squared mean, while one repeated prime contributes the integral $\int\alpha\mathbb E[\min(A,C_j)^2]d\alpha$. As in the near-window transfer, the log mass for the complete $H$-term window differs in mean square by $o(1)$ from the sum of the $H$ single-site deficits: bounded fixed primes and prime-power exceptional sets have vanishing total normalized cost, and larger primes belong to at most one shift and have the exact local binomial transfer. Summing the variances proves the formula. [Fixed-modulus carry simplex](../medium-sieve/README.md) [One-site binomial digit law](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)
