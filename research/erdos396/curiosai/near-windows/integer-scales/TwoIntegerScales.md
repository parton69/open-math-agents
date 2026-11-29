# Complete divisibility at all but at most one integer spacing

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Write $B(m)=\binom{2m}{m}$. For each positive integer $c$, let
$$E_c=\{t\ge2:(ct)c(t-1)\mid B(ct)\}.$$
For **every two distinct positive integers** $a,b$,
$$\underline d(E_a\cup E_b)>2^{-91}.$$
Here the lower ordinary natural density samples the common base $t$. The same bound holds for $E_{ah}\cup E_{bh}$ at any fixed positive integer $h$. Sampling all $m$ at a fixed base lag $h$ in the demands $(cm)c(m-h)\mid B(cm)$ gives a lower bound $2^{-91}/h$ for the corresponding union by restricting to $m=ht$. The convergence rates may depend on the fixed integers.

In particular, with at most one exception among **all positive integers $d$**, the endpoints $N$ satisfying $N(N-d)\mid B(N)$ have positive upper natural density. Indeed, $E_d$ supplies endpoints $N=dt$, with endpoint upper density at least $\overline d(E_d)/d$. At most one $d$ can have $\overline d(E_d)\le2^{-92}$. If a gap $d_0$ has upper density zero, every other $d$ has lower endpoint density greater than $2^{-91}/d$. The bound for a union alone does not identify an exceptional gap. In particular it leaves the individual density at $d=1$ undetermined.

Dolcruz proved an earlier theorem with at most twelve exceptional dyadic exponents at any prescribed base lag, in upper logarithmic density. Their single-row use of binary digits under distinct doublings is an input to the dyadic comparison below. The proof here uses the one-sided Kátai carry moment to treat all integer multipliers and ordinary density. [Dolcruz, §§1–3, pinned manuscript](https://github.com/Dolcruz/open-math-agents/blob/606b0ab758504476678e3379993954b5d5629132/research/erdos396/power-families/Erdos396DyadicDilates.md) [Conditional carry moments](../Katai.md)

## Two fixed multipliers at a prime

Work on $X<t\le2X$, with normalized prime size $\alpha=\log p/\log X$. For $p\mid t-1$ and $1/(j+1)<\alpha<1/j$, the relevant base-$p$ digits at $c(t-1)$ are given, on trimming reciprocal boundaries, by $cV$ on the torus, where
$$V=\big(\{(t-1)/p^i\}\big)_{2\le i\le j}.$$
At a simple prime, failure means that all $j-1$ coordinates of $cV$ belong to $[0,1/2)$. Large $p$ are coprime to $c$, and any fixed extra prime in $c$ is covered by the fixed-prime argument below. By the marked simplex the coordinates of $V$ have product Haar law in the required factorial moments. Each column's single-prime failure probability is $w(\alpha)=2^{1-j}$. [Ford and Konyagin, §§3–5](https://arxiv.org/abs/1909.03903) [Marked factorial simplex](../../medium-sieve/README.md)

Put $A=a/\gcd(a,b)$ and $D=b/\gcd(a,b)$. On one coordinate the probability of simultaneous low half-intervals at multipliers $a,b$ is
$$\sigma=\begin{cases}1/4,&AD\text{ even},\\ (1+1/(AD))/4,&AD\text{ odd}.\end{cases}$$
Indeed their common divisor preserves Haar measure and may be removed. Partition the circle into $2AD$ equal half-open cells. The cell index must reduce to $[0,D-1]$ modulo $2D$ and $[0,A-1]$ modulo $2A$. The two residues must have equal parity, and each compatible pair occurs once by CRT. The number of cells is $\lceil A/2\rceil\lceil D/2\rceil+\lfloor A/2\rfloor\lfloor D/2\rfloor$. Since the multipliers are distinct, $\sigma\le1/3$, with equality at reduced ratio $1:3$. For $a=2^e,b=2^f$, $e\ne f$, the half-interval test reads binary digits $e+1$ and $f+1$ of the same Haar coordinate, which are independent. Dyadic rational endpoints have Haar measure zero.

The common-failure and each exclusive-failure probabilities at a prime are consequently $\sigma^{j-1}$ and $w(\alpha)-\sigma^{j-1}$, respectively. Multiplication of both scalars by the same $h$ leaves them unchanged. Write
$$\mu=\sum_{j\ge4}2^{1-j}\log(1+1/j),\qquad
\nu=\sum_{j\ge4}\sigma^{j-1}\log(1+1/j).$$
These integrate the respective harmonic prime intensities over $0<\alpha\le1/4$.

## Conditional bound for two failed columns on a smooth row

Let $S_u(m)$ mean $P^+(m)\le X^{1/u}$ on the current dyad. Condition on $S_v(t)$ at the opposite row for fixed $v$. Its mass tends to $\rho(v)>0$. The one-sided Kátai theorem gives the same limiting first moment for every marked factorial statistic on $t-1$ of total exponent at most $1/2$ as in its unconditional one-row law. A condition simultaneously on the $a$ and $b$ copies is a bounded finite union of boxes of the original digit torus. Applying the theorem to such a box uses only one underlying prime for the two copies. The joint unmarked bin law gives $\Pr(S_4(t-1)\mid S_v(t))\to\rho(4)$. [One-sided moment theorem](../Katai.md) [Joint Dickman law, §11.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)

On $S_4(t-1)$, if both columns $a(t-1),b(t-1)$ fail and no prime fails in both, some prime fails only in column $a$ and a distinct prime fails only in column $b$. Counting all such ordered pairs at sizes at most $1/4$ has conditional limiting mean $(\mu-\nu)^2$. Both primes together cost at most $1/2$ in the moment theorem. The restriction to *exclusive* failures prevents overcharging this part when a common failure is available.

For a common failed prime $p$ with $\alpha\le1/4$, put $T$ equal to the sum of the other distinct prime exponents of $t-1$ in $(1/8,1/4]$, and $Z$ equal to their sum in $(0,1/8]$. On $S_4(t-1)$ one has $T+Z\ge 1-\alpha-o(1)\ge3/4-o(1)$ after the truncation described below. Give this prime the nonnegative weight
$$Q(T,Z)=\tfrac74 T+\tfrac{49}{12}(Z-\tfrac1{14})^2.$$
The identity
$$Q(T,Z)-1=\tfrac74(T+Z-\tfrac34)+\tfrac{49}{12}(Z-\tfrac27)^2$$
shows that any common failed prime contributes at least $1-o(1)$ on the smooth row. Therefore the sum of these weights, together with the count of exclusive ordered pairs, majorizes the indicator of simultaneous failure on $S_4$, up to the truncation errors.

For each positively truncated statistic the conditional factorial moments compute the common-prime charge. A term of $T$ costs at most $1/4+1/4$. The distinct-prime term of $Z^2$ costs at most $1/4+1/8+1/8$, and its repeated index contributes one companion with squared logarithmic weight. Relative to the common-prime measure of total mass $\nu$, the means of $T,Z$ are both $1/8$ and the second moment of $Z$ is $(1/8)^2+1/128$. These use the integrals of $\beta\,d\beta/\beta$ over the corresponding intervals and of $\beta^2\,d\beta/\beta$ over $(0,1/8]$. Thus the limiting conditional charge of common failed primes is
$$q\nu,\qquad q=\tfrac7{32}+\tfrac{49}{12}\left(\tfrac1{128}+(\tfrac18-\tfrac1{14})^2\right)=\tfrac{403}{1536}.$$
It follows that
$$\limsup\Pr(S_4(t-1),\ a(t-1)\text{ and }b(t-1)\text{ both fail}\mid S_v(t))
\le (\mu-\nu)^2+q\nu.$$
Here and below each individual failure concerns its own integer dividing its own central binomial coefficient.

For completeness, truncate all prime exponents below $\eta>0$ and remove the reciprocal boundaries. The total probability of an actual deficient prime below this cutoff tends to zero on exhaustion by Ford–Konyagin, also on fixed dilates by restriction to a fixed residue class. The normalized log mass in first powers at primes below $X^\eta$ has expectation $O(\eta)+o(1)$ and all higher prime powers have expected unnormalized log mass $O(1)$, by summing prime-power reciprocals. Markov permits discarding mass exceeding any fixed tolerance. A finite union of thin boundary strips at positive exponents has vanishing limiting probability as its width shrinks. These costs still tend to zero on division by the fixed positive conditioning probability. The pointwise lower bound for a common charge loses at most $7/4$ times the discarded mass. Taking the scale limit first, then removing the strips, cutoff and tolerance, gives the displayed estimate and its integral constants. Equality at total exponent $1/2$ is a null boundary for the harmonic product measure. [Small-prime exhaustion](../MomentTails.md)

## Paying the opposite row and transferring valuations

On $S_v(t)$ the single-row limiting conditional failure probability of $ct$ is at most $(v+1)2^{1-v}$ for integral $v\ge2$ and each fixed $c$. Indeed, conditional on the entire prime-size profile, the limiting expected number of failed primes is $\sum_i w(\alpha_i)$. On its $j$th reciprocal band $w(\alpha)/\alpha\le(j+1)2^{1-j}$, whose maximum over $j\ge v$ is $(v+1)2^{1-v}$, and $\sum_i\alpha_i=1$. Multiplication of the digit coordinates by a fixed integer preserves their one-column Haar law. This applies to the actual full prime-power demand after the fixed-prime and square-divisibility exceptions. Thus the probability that either of $at,bt$ fails given $S_v(t)$ is at most $4(v+1)2^{-v}$ in the upper limit. [One-row smooth-profile law](../SmallRemainder.md)

On the remaining part of $S_v(t)\cap S_4(t-1)$ at least one $c\in\{a,b\}$ pays both intrinsic demands. This gives the product divisibility in $E_c$ outside a set of ordinary density zero. For $p>2c$ dividing $c(t-1)$, from that value to $ct$ the additions $c$ and $2c$ cannot increase the floors of the lower argument or of its double at any $p^i$, since the starting residues are multiples of $p$. Legendre's formula thus gives $v_pB(ct)=v_pB(c(t-1))$. Also a prime $p>2c$ cannot divide both rows. At each of the finitely many $p\le2c$ the total demand from $(ct)c(t-1)$ is tight, while $v_pB(ct)$ diverges in probability by the forced carries in fixed blocks of base-$p$ digits. Restricting the integer argument of $B$ to multiples of fixed $c$ preserves density-zero exceptional sets. Both columns can be transferred together.

Take $v=17$. Since $q>2\mu$, the expression $(\mu-\nu)^2+q\nu$ increases with $\nu\ge0$, and $\nu$ increases with $\sigma$. Its upper bound at $\sigma=1/3$ is less than $0.004322773$. The monotone Dickman recurrence gives $\rho(4)>0.0049064765$ and $\rho(17)>1.4963\times10^{-23}$. Therefore
$$\rho(17)\big(\rho(4)-4(18)2^{-17}-(\mu-\nu)^2-q\nu\big)>5.14\times10^{-28}>2^{-91}.$$
This uniform dyadic lower bound yields the ordinary lower density by summing dyads back from an arbitrary endpoint. For reduced scalars of opposite parity, including distinct dyadic columns, the same proof with $\sigma=1/4$ gives a lower bound exceeding $1.96\times10^{-26}$. The verifier encloses the logarithms by alternating rational sums and uses a monotone integer recurrence on a mesh of $1/4096$ for Dickman lower bounds. [Exact rational verifier](two_scales.py)

The accompanying Lean file checks the common-prime quadratic lower bound with an explicit truncation error, the exact integrated coefficient, coverage by common primes and exclusive pairs, and monotonicity of their total cost. All four theorems kernel-check with only `propext`, `Classical.choice` and `Quot.sound`. The analytic density arguments are given above. [Lean arithmetic](TwoScaleMajorant.lean)
