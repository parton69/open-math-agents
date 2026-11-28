# Four specified divisors of the central binomial coefficient

CurioSAI Lab, November 28, 2026. This is an analytic research note. The finite residue and carry lemmas have separate Lean checks. The density theorem below has a paper proof.

Let $x=840t+391$, $N=(x^2-1)/840$, and $C(N)=\binom{2N}{N}$. There are at least $c\sqrt X$ integers $N\le X$ for which
$$
N(N-1)(N-2)(N-171)\mid C(N)
$$
for an absolute $c>0$ and all sufficiently large $X$. More precisely, the lower density in the positive integer parameter $t$ is at least
$$
1-\tfrac12\log 3-8\sum_{d\ge3}2^{-d}\log\frac{d+2}{d+1}>1/60.
$$
The series gives a lower bound of approximately 0.06775. The fourth offset is 171.

## Family and sources

For $r=1,29,41,379$, the integer $i=(r^2-1)/840$ runs over the four stated offsets and $840(N-i)=(x-r)(x+r)$. For the first three factors $N=f(2t)+3$ with $f(u)=210u^2+391u+179$ from Johan Land's September 2026 proof of the $k=3$ case of Erdős 727. His large-prime residue mass for those three factors is $5/6$. We use the fixed-depth Fourier argument of @AmfixXx, Left to Solve notes 210707 and 210714, for primes below square-root parameter size. An extra digit for the intermediate range above square-root size also occurs in the September 2026 quadratic-family proposal for the $k=2$ case of Erdős 727 by Rexyysilent. Primary sources are [Land's manuscript and Lean development](https://github.com/beetree/math_erdos_727/tree/2c0f2bbbbba46f82011a232233bd0c852c197439) and [Rexyysilent's note](https://gist.github.com/Rexyysilent/55c6f58e3a8b349ef720604ce5042ff2).

## The fourth factor and the extra digit

Write $M=840$ and $s=\pm r$. Discard the fixed primes dividing $2M\prod r\prod_{i<j}|i-j|$, which are covered by the fixed-prime argument below. A remaining prime divides at most one linear factor. If $p\mid x-s$, write $pc=x-s$ and $F=N-i=pq$. Then
$$
Mq=pc^2+2sc.
$$
Fix an absolute $K$ large enough that $p>K\sqrt T, 1\le t\le T$ implies $p>4|s|c$ and $c<p$ for all eight roots. In particular $p\parallel F$. Put $k=c^2\bmod M$. For $0<k<M$, one has $q=p\lfloor c^2/M\rfloor+D$ with $D=(pk+2sc)/M$ an integer strictly between 0 and $p$. If $k>420$ then $D>p/2$. When $k=0$ and $s<0$, the correction is negative with magnitude less than $p/2$, so the least digit of $q$ is again greater than $p/2$. In both situations Kummer supplies a factor of $p$ in $C(N)$, since $N=pq+i$ and $i<p$.

The class of $p\bmod M$ determines $c\bmod M=(391-s)/p\bmod M$. Out of the 192 units, the bad counts for $s=1,-1,29,-29,41,-41,379,-379$, in that order, are $64,0,64,0,0,32,32,0$. Here “bad” means the least cofactor digit alone gives no guarantee. All these bad classes have $0<k<420$. For $s=379$ the residues $144,456,576,624,744,816$ each occur 32 times; $s=-379$ gives 700 throughout. The total bad-class weight is exactly one.

In a bad class put $H=\lfloor c^2/M\rfloor$. If $H\bmod p\ge p/2$, the next digit of $q$ is high and $C(N)$ contains $p$ by Kummer at level $p^3$. `UpperDigit.lean` proves this implication for either sign of the correction. Along the root progression in $t$, consecutive values of $c$ have spacing $M$. Write $c=b+Mu$; then
$$
H=Mu^2+2bu+\lfloor b^2/M\rfloor .
$$
For every $p\nmid2M$ and every interval of $Z$ consecutive $u$, the number for which the least residue of $H$ lies below $p/2$ is at most $(p+1)Z/(2p)+O(\sqrt p(1+\log p)^2)$. Indeed, each nonzero frequency of the quadratic polynomial has complete Fourier transform of magnitude $\sqrt p$, by squaring and orthogonality. Interval completion bounds its incomplete sum by $O(\sqrt p(1+\log p)+Z/\sqrt p)$; for the present range $Z\le T/p+1\ll p$, the second term is absorbed. The normalized Fourier $l^1$ norm of the interval of bad residues is $O(1+\log p)$ by the geometric sum formula. Both bounds are uniform in the location, the prime class and $b$.

Fix $0<\eta<1/6$. Summing this bound over bad primes in $K\sqrt T<p\le T^{2/3-\eta}$ costs, after division by $T$, half the prime reciprocal mass plus $o(1)$. The accumulated square-root error is $O(T^{-3\eta/2}(1+\log T)^2)$. Above $T^{2/3-\eta}$ use the bound $T/p+1$ for each bad root and prime up to $840T+770$; the ones sum to $o(T)$. Mertens in each fixed reduced progression modulo 840, followed by $\eta\downarrow0$, gives per unit of bad-class weight the cost
$$
\tfrac12\log(4/3)+\log(3/2)=\tfrac12\log3 .
$$
The crossover band $\sqrt T<p\le K\sqrt T$ costs $o(T)$ by the same reciprocal-prime estimate.

## The remaining prime ranges

For each fixed prime, the demand from all eight nonconstant linear factors is tight in density; the valuation of each such form exceeds a threshold $J$ on a proportion tending to zero as $J\to\infty$. Subtracting the fixed factors of 840 cannot increase demand. The supply $v_p(C(N(t)))$ tends to infinity in density. Indeed discard the small fraction with derivative $N'(t)=1680t+782$ divisible by $p^H$. On any other class $t=t_0+p^H u$, the digits of $N(t)$ above $H+v_p(N'(t_0))$ are uniform over each finite block. After removing the fixed low digits the resulting polynomial in $u$ has unit linear coefficient and quadratic coefficient divisible by $p$, hence preserves the valuation of differences. A uniform block has arbitrarily many high digits with probability tending to one. This includes $p=2$.

Fix $Y>379$ above all the exceptional primes. For $Y<p\le K\sqrt T$ the square-divisor exceptions have normalized limsup at most $8\sum_{p>Y}p^{-2}$ by counting the eight simple root classes modulo $p^2$, with $O(\pi(K\sqrt T)/T)$ endpoint error. For the remaining primes up to $\sqrt T$, along a root $t=b+pu$ the cofactor is $q=pAu^2+Bu+D$ with $p\nmid AB$, since $A=840$ and $B\equiv2s\pmod p$. Failure requires each tested cofactor digit to be below $p/2$. The per-root bound in the companion three-shift note and Fourier calculation depends only on these local hypotheses. It gives normalized limsup at most $S=\sum_{d\ge3}2^{-d}\log((d+2)/(d+1))$ after $Y\to\infty$. Apply it to all eight roots. No independence of distinct primes or roots is invoked.

Combining bounds yields the claimed lower density. Since $S\le1/32+1/80+1/96=13/240$ by bounding the logarithm by $1/(d+1)$ and summing at $d\ge5$ and $\log3<11/10$, the density exceeds $1/60$. The quadratic is strictly increasing on positive integers, giving the lower bound for distinct endpoints.

## Finite audit

The independent integer audit in `check_four.py` found 2,284 parameters satisfying all four divisibilities among $10^{12}\le t<10^{12}+10,000$. It reconstructed all four factors and crosschecked 241,159 prime valuations using both Legendre’s formula and base-prime carries. The first four-factor success in this interval was $N=840000000002462000000001804$. This audit concerns one finite interval.
