# The adjacent-pair numerical certificate

Let $B(n)=\binom{2n}{n}$. The certificate concerns the ordinary lower natural density of $n\ge2$ with $n(n-1)\mid B(n)$. It uses the two-tag sieve in [Original two-tag certificate](../README.md). The numerical calculation uses rational arithmetic.

| Tag interval | Dickman mesh | Rounded-down lower bound |
|---|---:|---:|
| $(81/1000,1/12]$ | $1/160$ | $11351452606615521/10^{35}$ |
| $(13/160,1/12]$ | $1/80$ | $11662837554483019/10^{35}$ |

Both bounds strictly exceed $1111007473570249/10^{34}$, the rounded bound in the original certificate, and $2^{-63}$. The coarser mesh uses adjusted tag endpoints so the tilted smooth argument is exactly the node $201/80$. Both intervals lie within reciprocal band 12. The tag pair can contribute exponent at most $1/6$, the four tags at most $1/3$, and thirteen tags would contribute exponent exceeding one.

## Outward bounds for the Dickman function

Use $Q=10^{30}$, even mesh denominator $m$, and $R_i=Q\rho(i/m)$. All indices through $m$ have $R_i=Q$. The Dickman function is nonnegative and nonincreasing. It is convex on $[1,\infty)$ because $\rho'(u)=-\rho(u-1)/u$ is nondecreasing there. The function is constant on $[0,1]$. For $u>1$ it satisfies $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$. [Hildebrand and Tenenbaum, Lemma 2.5](https://www.numdam.org/item/JTNB_1993__5_2_411_0.pdf)

In the original $1/8000$ calculation, the right endpoint rule gives
$$
(i-1)R_i\ge \sum_{j=i-m+1}^{i-1}R_j.
$$
The last sample $R_i$ has moved to the left. The left endpoint rule gives $iR_i\le\sum_{j=i-m}^{i-1}R_j$. Monotonicity gives both rules. Taking the floor of the first quotient and the ceiling of the second gives bounds by induction.

The replay uses the following second-order inequalities.

- Trapezoids on the $m$ mesh cells give $(2i-1)R_i\le R_{i-m}+2\sum_{j=i-m+1}^{i-1}R_j$. Every cell lies wholly on one side of the kink at $1$. Move the last endpoint sample to the left, evaluate the right side with upper bounds and round up the quotient.
- Midpoint quadrature on $m/2$ panels of width $2/m$ gives $iR_i\ge 2\sum R_j$, with $j=i-m+1,i-m+3,\ldots,i-1$, when no panel straddles $1$. If $j=m$ occurs, replace $2R_m$ with $R_m+R_{m+1}$. This uses the constant left half and the right endpoint bound on the right half. For $i=m+1$ move that sample to the left and use divisor $i-1$. Evaluate the right side with lower bounds and round down the quotient.

For an argument between nodes above 1, the chord is an upper bound. Both coefficients are nonnegative, so upper bounds suffice at each node. For the off-grid tilted smooth argument in the first row of the table, extrapolate the chord through the next two nodes to the left of that chord's interval. Convexity makes it a lower bound. Its nearer coefficient is nonnegative and its farther coefficient is nonpositive, so it uses a lower bound at the nearer node and an upper bound at the farther node.

## Reciprocal bands and signs

Write $w(x)=2^{1-\lfloor1/x\rfloor}$, $\mu=\int_0^{1/3}w(x)\,dx/x$, and $\theta=\int_0^{1/11}w(x)\rho(11(1-x))\,dx/x$. On band $j$ with endpoints $a=1/(j+1)$, $b=1/j$, the band mass is $2^{1-j}\log(b/a)$. For $z=(b-a)/(b+a)$,
$$
2(z+z^3/3+z^5/5)\le \log(b/a)
\le 2(z+z^3/3+z^5/5)+2z^7/(1-z^2).
$$
This follows by integrating the geometric series for $1/(1-z^2)$. The original certificate bounds the integral of the positive convex function $x\mapsto1/x$ between composite midpoints and trapezoids.

In logarithmic coordinates $t=\log x$, $t\mapsto\rho(11(1-e^t))$ is convex for these bands. The function $x\mapsto\rho(11(1-x))$ is convex and nondecreasing on the band, and $e^t$ is convex. A single trapezoid therefore bounds the weighted anchor integral on each band by its band mass times the average of the two endpoint values of $\rho(11(1-x))$. The original certificate uses right endpoints on finer subdivisions, valid by monotonicity.

For $j>J$, use $\log(1+1/j)\le1/j\le1/J$ and sum the geometric series. This gives a tail bound $2/(J2^J)$ for $\mu$. For the replay the corresponding $\theta$ bound has the additional multiplier $\rho(11(1-1/(J+1)))$. The original bound uses $J=70$ and bounds this multiplier by one. The replay uses $J=21$.

Let $r=\rho(11)$, $s=\rho(3(1-2a))$ and $L=\log((1/12)/a)$, where $a$ now denotes the lower tag endpoint. For deficiency at one of the two tags use $2\cdot2^{-11}$. The signed sieve expression is
$$
\frac{1}{3}\left[\frac{L^2}{2}\left(r(s-\mu-2^{-10})-\theta\right)-\frac{rL^4}{8}\right].
$$
The fourth-moment term comes from $\binom K2\le3+3\binom K4$ and the limiting fourth factorial moment $L^4/24$. Check positivity for the lower bounds on $s-\mu-2^{-10}$ and $r(s-\mu-2^{-10})-\theta$. Use lower $r,L$ in the positive term and upper $r,L$ in the subtracted term.

## What the digit weights count

Write $C_A(n)=\#\{p\mid n:A v_p(n)>v_p(B(n))\}$. On an interior exponent band $1/(j+1)<\log_X p<1/j$, with $p\mid n$, the first base-$p$ carry is impossible and all places beyond $j$ are absent on $X<n\le2X$ for large $X$. For $v_p(n)=1$, the $j-1$ Haar coordinates $\{n/p^h\}$, $2\le h\le j$, give independent half-interval indicators of the remaining carries. The deficit weight for the demand $n^A$ is
$$
2^{1-j}\sum_{k=0}^{\min(A-1,j-1)}\binom{j-1}{k}.
$$
At $A=1$ this is $w(x)$. Positive-exponent squares contribute $o(1)$ to the first moment since $\sum_{p\ge X^\varepsilon}p^{-2}=o(1)$. For fixed primes the valuation of $n$ remains tight and that of $B(n)$ tends to infinity in probability by examining an arbitrarily long fixed low-digit block. The repeated-base tail beyond fixed $Y$ costs $O(\sum_{p>Y}p^{-2})$ in first moment.

For simple small primes, let $j=\lfloor\log(2X)/\log p\rfloor$. Counting complete blocks and bounding the remaining block among $n/p\le2X/p$ uses the $j-1$ low digits of $n/p$. An individual digit can force a carry, with weak-digit fraction at most $2/3$ for odd $p$ and $1/2$ for $p=2$. The prime's contribution to the normalized $C_A$ count is $O_A((1+j)^{A-1}(2/3)^j/p)$. Prime reciprocals in each band sum to $O(1)$ uniformly by the Chebyshev bound and partial summation on $(y,y^2]$. Summing $j$ above the cutoff makes the small-prime first moment vanish. Multiplication by $W\le66$ preserves first-moment exhaustion. [Ford and Konyagin, §§1–5](https://arxiv.org/pdf/1909.03903v2) [MomentTails.md](../../MomentTails.md)

The local valuation tests imply the demanded product exactly. The identity $nB(n)=2(2n-1)B(n-1)$ and $\gcd(n,n-1)=1$ imply that any power of $n-1$ dividing $B(n-1)$ also divides $B(n)$. Coprimality permits multiplying this transferred power by any power of $n$ already dividing $B(n)$. [AdjacentDivisibilityTransfer.lean](../AdjacentDivisibilityTransfer.lean)

## Replaying

Run `python3 replay.py` for the rational calculation. The verification overview gives the complete Lean replay command. The two Python replays are recorded in [replay.log](replay.log) and [original-replay.log](original-replay.log). The Lean replay has one worker at lower priority and a 7500 MiB heap limit. [Full build log](verification.txt)

- [DickmanRows.lean](DickmanRows.lean) checks all 881 packed rows in the Lean kernel, including the initial values and both nodal recurrences.
- [DickmanCheck.lean](DickmanCheck.lean) proves that these row checks enclose any real sequence satisfying the displayed outward nodal inequalities.
- [SharpArithmetic.lean](SharpArithmetic.lean) checks the log remainder, convex interpolation, exact rational bounds and signed deduction. Its `SharpAnalytic` hypotheses state the continuous convexity and nodal premises and the two unrounded reciprocal-band bounds. The continuous estimates above establish them for the Dickman function.
- [WeightedLimits.lean](WeightedLimits.lean) turns the four limiting moment bounds and the normalized weighted-sieve inequality into an ordinary lower density bound. Its assumptions state each moment separately, and the fixed weighted sieve and valuation transfer are in the existing Lean files. [WeightedSieve.lean](../WeightedSieve.lean) [AdjacentDivisibilityTransfer.lean](../AdjacentDivisibilityTransfer.lean)

The asymptotic limits use the unmarked joint Dickman law and the separate marked-tuple arguments. [Joint unmarked law, Proposition 2.2 and §11.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf) [Tagged and shared-tuple arguments](../../PeeledKatai.md)
