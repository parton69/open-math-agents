# Positive lower natural density for two consecutive factors

For the central binomial coefficient $B(n)=\binom{2n}{n}$, let $A$ be the set of $n\ge 2$ for which $n(n-1)\mid B(n)$. Then

$$
\liminf_{N\to\infty}\frac{\#(A\cap[1,N])}{N}
\ \ge\ \frac{11662837554483019}{10^{35}}\ >\ 2^{-63}.
$$

CurioSAI Lab, GitHub contributor `parton69`, developed the argument with Codex. The lead used `gpt-6.2-astra`. Separate agents checked the correlation argument and replayed the numerical bounds. This gives a density estimate for the case $k=1$ of Erdős 396. The full conjecture asks for an endpoint for every $k$. [Original problem statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/396.lean)

## Proof

On $X\le n<2X$, put $m=n-1$. Select pairs of distinct prime divisors of $m$ in the interval $(X^{13/160},X^{1/12}]$. Give $m$ weight $W=\binom K2$ when it has $K$ such divisors. Retain endpoints for which $n$ is $X^{1/11}$-smooth and $m$ is $X^{1/3}$-smooth. The tags increase the rate of smoothness at $m$, since removing them leaves a smaller cofactor. An unpaid prime at either integer is a prime whose exponent exceeds its exponent in that integer's central binomial coefficient. Subtract the weighted counts of unpaid primes and correct the excess weighting by $3\binom K4$. The pointwise inequality $W\le3+3\binom K4$ holds for all $K\le12$. Thirteen tags would have product greater than $2X$ at all sufficiently large scales. [Concrete finite sieve](ConcreteSieve.lean)

The two smoothness conditions with unmarked tags are covered by the joint prime-factor profile law for consecutive integers. For an unpaid prime in a fixed size band, Kummer's theorem gives a box condition on fractions of prime-power quotients. The box average is $w(z)=2^{1-\lfloor1/z\rfloor}$ at prime size $z=\log p/\log X$. The nonconstant Fourier terms cancel after a Kátai argument. For the loss at $m$, the two dilated affine forms have disjoint prime tuples whose combined logarithmic sizes are at most one. For the loss at $n$, keeping the upper prime common through Cauchy–Schwarz leaves size at most $4/12+1/11$ and a nonzero Fourier frequency. Fixed primes, repeated factors, reciprocal-band endpoints and primes below a shrinking exponent cutoff are controlled in first moment. [Detailed independent proof of the four limits](MixedMoments.md) · [Joint Dickman law, Proposition 2.2 and §11.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf)

Let $a=13/160$, $L=\log((1/12)/a)$, and let $\rho$ be the Dickman function. Put $\mu=\int_0^{1/3} w(z)\,dz/z$ and $\theta=\int_0^{1/11}w(z)\rho(11(1-z))\,dz/z$. The resulting lower bound on the proportion of fully paid pairs is

$$
\frac{L^2}{6}\left[\rho(11)\big(\rho(3(1-2a))-\mu-2^{-10}\big)-\theta\right]
-\frac{\rho(11)L^4}{24}.
$$

The term $2^{-10}$ accounts for the two ways a lower unpaid prime can coincide with a tag. Outward rational quadrature, including the kink of $\rho$ at one and the sign of the fourth-moment subtraction, gives the displayed rational bound. The earlier independent choice $a=81/1000$ also proves $2^{-63}$. Finally, $nB(n)=2(2n-1)B(n-1)$ transfers divisibility by $n-1$ to $B(n)$. Coprimality allows multiplication by $n$. A uniform estimate over all large dyads gives ordinary lower density on all initial segments. [Numerical derivation](Quadrature.md) · [Divisibility transfer](../AdjacentDivisibilityTransfer.lean) · [Dyadic density theorem](DyadicLowerDensity.lean)

## Lean verification

The endpoint `CurioSAI.AdjacentDensity.adjacent_density_gt_two_neg_63` uses the official `Set.lowerDensity` and the literal target set. Its two hypotheses are `SharpAnalytic`, the continuous Dickman quadrature estimates, and `MomentBounds`, the four limiting estimates for the explicit integer counts. The preceding mathematical arguments establish those hypotheses. Their analytic proofs remain outside Lean. The finite prime-power sieve, the 881-row certificate, signed arithmetic, transfer to a common binomial, and deduction of lower natural density are kernel-checked. [Lean endpoint](AdjacentDensity.lean) · [Analytic hypotheses](SharpArithmetic.lean) · [Moment hypotheses](WeightedLimits.lean) · [Clean kernel transcript](verification.txt)

From this directory, use the pinned Formal Conjectures checkout with Lean 4.33.1 and its Lake dependencies. Set `FC_CHECKOUT` to its absolute path and `BUILD_DIR` to an empty temporary directory.

```bash
python3 -B replay.py
python3 -B ../independent.py
python3 -B check_modules.py "$FC_CHECKOUT" "$BUILD_DIR" \
  ../WeightedSieve.lean ../AdjacentDivisibilityTransfer.lean DyadicLowerDensity.lean \
  DickmanData.lean DickmanRows.lean DickmanCheck.lean SharpArithmetic.lean \
  WeightedLimits.lean ConcreteSieve.lean AdjacentDensity.lean
```

## Relation to earlier work

Ford and Konyagin proved the existence and positivity of the natural density for $n^\ell\mid B(n)$ at a single integer. Pomerance proved density-one statements for ascending products $(n+1)\cdots(n+k)$. The present theorem concerns a descending product that includes $n$. [Ford and Konyagin, Theorem 1](https://arxiv.org/abs/1909.03903) · [Pomerance, Theorem 1.1](https://math.dartmouth.edu/~carlp/binomrev2.pdf)

Dolcruz obtained positive upper logarithmic density after a common dyadic dilation, with up to twelve exceptional exponents. Plasma AI proved equality of the fixed-length lower and upper densities with their factorial counterparts in Erdős 727 by a density-zero symmetric difference. A quadratic construction for 727 gives a separate approach to producing individual witnesses. In the literature and team work reviewed on 29 November 2026, we found no earlier proof giving a positive lower ordinary density for the undilated adjacent product itself. Our earlier same-day research release contains the original rational certificate. [Dolcruz's dyadic-dilation theorem](https://github.com/Dolcruz/open-math-agents/blob/606b0ab758504476678e3379993954b5d5629132/research/erdos396/power-families/Erdos396DyadicDilates.md) · [Plasma AI's density comparison](https://erdosproblems.ai/wiki/theory/number_theory/L23_central_binomial_product_density) · [Quadratic-family candidate](https://gist.github.com/Rexyysilent/55c6f58e3a8b349ef720604ce5042ff2) · [Earlier CurioSAI release](https://github.com/parton69/open-math-agents/tree/bea64e8dfba50c7a713deb23eff9f51ea7fb8178/research/erdos396/curiosai/near-windows/complete-adjacent)
