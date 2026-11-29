# Repeated-prime failures in central binomial divisibility

CurioSAI Lab, @parton69, Codex (gpt-6.2-astra), 29 November 2026.

For positive integers $w,M,b$, an integer $a\ge2$, and a residue class $r$ modulo $M$, put

$$P_w(n)=\prod_{i=0}^{w-1}(n-i),\qquad B(n)=\binom{2n}{n}.$$

Let $E_{a,b,w,M,r}(Y)$ count integers $w\le n\le Y$ with $n\equiv r\pmod M$ for which at least one prime $p$ satisfies

$$v_p(P_w(n))\ge a,\qquad v_p(B(n))<b\,v_p(P_w(n)).$$

**Theorem.** With all parameters fixed, $T=\log Y$, $\alpha=\log 2$, $c=a-1$, and $K=ab-1$,

$$E_{a,b,w,M,r}(Y)\sim
\frac{2^a w\sqrt{\pi}\,c^{K/2-1/4}}{M K!\,\alpha^{K/2+5/4}}
Y T^{(2K-1)/4}\exp(-2\sqrt{c\alpha T}).$$

The same formula holds when the tested event is that some $i<w$ and some prime $p$ satisfy $v_p(n-i)\ge a$ and $v_p(B(n-i))<b\,v_p(n-i)$. In particular, the count for $a=2,b=1$ is asymptotic to

$$\frac{4w\sqrt{\pi}}{M(\log 2)^{7/4}}
Y(\log Y)^{1/4}\exp\bigl(-2\sqrt{(\log 2)\log Y}\bigr).$$

For either event the exceptional set has density zero, and its count is larger than $Y^{1-\eta}$ for every fixed $\eta>0$ and all sufficiently large $Y$. The residue $r\equiv-1\pmod M$ applies to the progressions used in Erdős 396. The argument below is the full analytic proof. The independent review checks the case $a=2,b=1$, including the carry count, overlaps between primes, and the constant. [Independent arithmetic audit](IndependentAudit.md)

## Restriction to the primes contributing to the main term

Write $L=\sqrt T$ and, for a prime $p$, put $u=\log p$ and $J_0=\lfloor T/u\rfloor$. Kummer's theorem says $v_p(B(n))$ is the number of outgoing carries in doubling $n$ in base $p$. A digit $d$ with $2d\ge p$ forces a carry. On a complete set of $J$ digits the number $S$ of such digits is binomial with success probability $r_p=\lfloor p/2\rfloor/p\ge1/3$. The generating function at $1/2$ gives

$$\Pr(S<J/6)\le 2^{J/6}(1-r_p/2)^J\le(15/16)^J.$$

Counting a possible incomplete period by one complete period costs at most a factor of two whenever the range contains a complete period. Ford and Konyagin use the same fixed-prime digit and large prime-square separation in their study of central binomial divisibility. [Ford and Konyagin, *Divisibility of the central binomial coefficient*](https://doi.org/10.1090/tran/8183)

For each of the finitely many primes $p\le2w$, a window valuation at least $J_0/(6b)$ forces some entry to be a multiple of $p^{\lceil J_0/(6bw)\rceil}$. This costs $O_w(Yp^{-J_0/(6bw)}+1)$ endpoints. A smaller deficient valuation requires $S<J_0/6$ in the base-$p$ digits of $n$, costing $O(Y(15/16)^{J_0})$. These exceptions are $O_{b,w}(Y^{1-\eta})$ for some $\eta>0$. For the intrinsic criterion, apply the same bound to each entry instead.

For $p>2w$ at most one entry has positive $p$-valuation. Writing $n-i=p^e q$ does not change the digits of $q$ when forming $n=p^e q+i$, and the lowest digit $i<p/2$ cannot carry. Thus the intrinsic and common-binomial criteria coincide at these primes.

For $2w<p\le \exp(\varepsilon L)$, include only multiples $n-i$ of $p^a$ and put $J=J_0-a$. A valuation $e\ge J/(6b)$ is counted by multiples of $p^{\lceil J/(6b)\rceil}$. For a smaller deficient valuation the first $J$ digits of $(n-i)/p^a$ have $S<J/6$. These two counts sum to $O_{a,b}(Yp^{-a}\exp(-\kappa_bJ))$ for some $\kappa_b>0$, uniformly in $p$. For example, the first bound uses $p^{a-\lceil J/(6b)\rceil}\le 2^{a-J/(6b)}$ for large $Y$, and the second uses the generating function above. Since $J\ge L/\varepsilon-a-1$, choose $\varepsilon>0$ small enough that the total over these primes and offsets is negligible on the asserted scale. For $p>\exp(HL)$ count all multiples of $p^a$. The bound $O_{a,w}(Y\exp(-cHL))$ is negligible for a sufficiently large fixed $H$.

For the remaining primes $\exp(\varepsilon L)<p\le\exp(HL)$, put $z=1/L$ and $D_p=1-r_p+r_p z$. If $n-i=p^e q$ has exact valuation $e$, the deficiency makes the number of forced high digits among the first $J_0-e$ digits of $q$ less than $be$. Markov's inequality gives probability at most $z^{-be}D_p^{J_0-e}$. Including all multiples of $p^e$ in this estimate and allowing the partial period, the count is at most

$$2Y D_p^{J_0}(p z^b D_p)^{-e}.$$

Uniformly in this range $D_p^{J_0}\ll_{\varepsilon}2^{-J_0}$ and $p z^b D_p\gg p/L^b$. The sum over $e\ge a+1$ is therefore $O_{a,b,\varepsilon}(Yp^{-(a+1)}L^{b(a+1)}2^{-J_0})$. At valuation $a$, at most $K$ high digits are permitted. Summing the first $K+1$ binomial terms gives the bound $O_{a,b,\varepsilon}(Yp^{-a}L^K2^{-J_0})$. The higher valuations are smaller than this bound by a uniform factor $O(L^{b+1}e^{-\varepsilon L})$.

Use the classical Chebyshev bound for the number of primes to get $\sum_{e^j\le p<e^{j+1}}p^{-a}\ll e^{-cj}/j$. Set $s=\sqrt{\alpha T/c}$. The identity

$$cu+\frac{\alpha T}{u}=2cs+c\frac{(u-s)^2}{u}$$

bounds the sum over unit logarithmic bands above by $O_{a,b,w}(YL^{K-1}\sqrt{s}e^{-2cs})$. The same bound with a factor tending to zero as $A\to\infty$ holds for bands outside $|u-s|\le A\sqrt{s/c}$, by comparison with the Gaussian tail. We may thus count only exact valuation $a$ in this last interval, first for fixed $A$, then let $A\to\infty$.

## Digit counts and overlaps in the main range

Fix $A$ and $0<\delta<1/2$. Temporarily keep only primes with $\theta=\{T/u\}\in[\delta,1-\delta]$. With $J=J_0-a$, the quotient $q=(n-i)/p^a$ ranges over $p^\theta+O(1)$ complete periods of the $J$ lowest digits, with the last partial period contributing a relative $O(p^{-\delta})$ error. Its digit above those $J$ places is at most $p^{1-\delta}$ and so cannot carry, even with incoming carry one, for all large $Y$.

For odd $p=2h+1$, a digit strictly below $h$ stops a carry and a digit strictly above $h$ creates a carry. Choose exactly $K$ of the $J$ positions to be strictly high and all others to be strictly low. These $\binom{J}{K}h^J$ words give exactly $K$ carries. The upper count allows the equality digit and at most $K$ forced high digits. It is $\sum_{j=0}^K\binom{J}{j}h^j(h+1)^{J-j}$, giving a relative difference $O_K(J^{-1}+J/p)$. The lowest digit must be nonzero for exact valuation $a$, which changes the lower count by relative $O(1/p)$. For each choice of the other digits, the endpoint congruence selects one residue class modulo $M$ of that lowest digit, since $p\nmid M$ in the main range. Its allowed interval has length $p/2+O(1)$ whether it is high or low. This adds the uniform factor $M^{-1}(1+O(M/p))$ to the count. These finite digit controls have also been checked in Lean. [Exact carry and word-count lemmas](lean/RepeatedDigitPattern.lean)

At each such prime the $w$ possible offsets are disjoint. The count associated with the prime is

$$(1+o(1))\frac{wY}{M p^a}\frac{J^K}{K!}2^{-J},$$

uniformly on the retained phases. Replacing $Y-i$ by $Y$ for each offset or dropping the fixed lower cutoff changes the count by $O_w(1)$ at each prime, negligible after summing.

For distinct primes $p,q$ in the same range, relax the test at $p$ to $p^a\mid n-i$ and at most $K$ high digits in the first $J_0-2a-1$ digits of $(n-i)/p^a$. The fraction of accepted residue classes modulo $p^{J_0-a-1}$ is $O_{a,b,\varepsilon}(L^Kp^{-a}2^{-J_0})$. The Chinese remainder theorem multiplies this fraction by $q^{-a}$ on imposing $q^a\mid n-j$ for any second offset. The combined modulus is at most $Yq^a/p^{a+1}=o(Y)$ for fixed $A$, so allowing a partial period is harmless. Summing over the second prime contributes $O_a(e^{-cs+O_{a,A}(\sqrt{s})})$ relative to the one-prime upper count. Thus the sum of pairwise intersections is negligible. The first two Bonferroni inequalities convert the prime sum to the required count.

## Prime summation and the constant

Partition the interval in $u$ into cycles on which $T/u$ runs between consecutive integers. For fixed $A$ and $\delta$, the retained subintervals and discarded phase strips in each complete cycle have lengths bounded away from zero and infinity, since $|(T/u)'|\to c/\alpha$ uniformly. The prime number theorem and partial summation replace $\sum p^{-a}$ on each such logarithmic interval $[d,e]$ by $(1+o(1))\int_d^e e^{-cu}\,du/u$, uniformly. Indeed the prime-counting error is uniformly $o(x/\log x)$ on $x\ge\exp(s-A\sqrt{s/c})$, and the integral on a bounded logarithmic interval of positive minimum length has size comparable with $e^{-cd}/d$. The incomplete outer cycles cost $O_{a,b,w,A}(YL^{K-1}e^{-2cs})$. The logarithmic length of the excluded phase strips is $O_A(\delta\sqrt{s}+1)$, so their contribution is at most $O_{a,b,w,A}(\delta YL^{K-1}\sqrt{s}e^{-2cs})+o(YL^{K-1}\sqrt{s}e^{-2cs})$ for fixed $\delta$. This allows $\delta\downarrow 0$ after taking $Y\to\infty$. [Hadamard's prime number theorem](https://numdam.org/articles/10.24033/bsmf.545/)

Since $J\sim T/u$ and $2^{-J}=2^a e^{-\alpha T/u}2^{\{T/u\}}$, the integral after extracting $2^a wY/(M K!)$ is

$$\int_{s-A\sqrt{s/c}}^{s+A\sqrt{s/c}}
  \frac{T^K}{u^{K+1}}e^{-cu-\alpha T/u}2^{\{T/u\}}\,du.$$

On complete cycles change variables to $\tau=T/u$. Apart from the phase, the transformed integrand has the factor $\tau^{K-1}e^{-cu-\alpha T/u}$, which varies by relative $O_{a,b,A}(s^{-1/2})$ across a cycle. Therefore the mean phase factor is $\int_0^1 2^t\,dt=1/\alpha$. Next put $u=s+v\sqrt{s/c}$. The amplitude is asymptotic to $T^K/s^{K+1}$ and the exponent is $2cs+v^2+o(1)$ uniformly for $|v|\le A$. Letting $A\to\infty$, the integral is asymptotic to

$$\frac{T^K}{s^{K+1}}\sqrt{\frac{s}{c}}\frac{\sqrt{\pi}}{\alpha} e^{-2cs}.$$

Substituting $s=\sqrt{\alpha T/c}$ gives the theorem.

## Explicit estimate for one row

For $E(Y)=E_{2,1,1,1,0}(Y)$ and $Y\ge e^{729}$,

$$Y e^{-5\sqrt{\log Y}}\le E(Y)\le 10Y e^{-\sqrt{\log Y}/16}.$$

For the upper bound take $P=e^L$. Prime squares with $p>P$ cost at most $Y/\lfloor P\rfloor\le2Ye^{-L}$. For $p\le P$, put $J=\lfloor\log_pY\rfloor-2\ge L-3\ge24$ and write $n=p^2q$. The high digit bound gives at most $(2Y/p^2)(15/16)^J$ possibilities with fewer than $J/6$ forced carries. Valuation at least $J/6$ contributes at most $(4Y/p^2)2^{-J/6}\le(4Y/p^2)(15/16)^J$. Every deficient multiple of $p^2$ lies in one of these two classes. Now $\sum_{p\ge2}p^{-2}\le1$ and $6(16/15)^3+2<10$.

For the lower bound Bertrand's postulate gives an odd prime $e^L<p<4e^L$. Put $J=\lfloor\log_pY\rfloor-2$. Choose nonzero $q<p^J$ with all $J$ digits at most $(p-1)/2$, so $p^2q\le Y$ has no carries. There are at least $(p/2)^J/2>Y/(2p^3 2^J)$ such integers. Since $p<4e^L$, $J\le L$ and $L\ge27$, this exceeds $Y e^{-5L}$. The rational constants, finite digit counts and a normalized saddle integral can be inspected with `python3 check_counts.py`.

## Lean verification and provenance

Run `./verify.sh /path/to/formal-conjectures` using a checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache installed. The checked toolchain is Lean `v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

- [RepeatedPrimes.lean](lean/RepeatedPrimes.lean) proves that the intrinsic repeated-prime exception has density zero for every fixed window. It credits @kaleidoKurt's weighted fixed-prime theorem and @mijuny's digit-counting work. Its exact statement is the second hypothesis of [the #98940 reduction](https://github.com/lefttosolve2/open-math-agents/pull/98940). The official checker accepted the exact hypothesis locally using the proposed parent file with Git blob SHA `cfa9e3232a77506985cc43cfc4e1fd732f8e45dd`. The parent remained open at the time of packaging, so the proof had yet to be submitted as a dependent pull request. [Weighted affine theorem #60489](https://github.com/lefttosolve2/open-math-agents/pull/60489)
- [RepeatedDigitPattern.lean](lean/RepeatedDigitPattern.lean) proves the exact Kummer valuation when all digits avoid the equality digit, and counts the strict words with a prescribed number of high digits.
- [IndependentAudit.md](IndependentAudit.md) records the independent review of the $a=2,b=1$ analytic theorem. [check_counts.py](check_counts.py) checks the rational inequalities and finite digit patterns exactly. Its floating-point integral is a numerical check of the constant.
