# Two terms in the logarithm of the one-integer deficit tail

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

For a fixed positive integer $A$, let $C_A(n)$ count the different primes where $n^A$ fails to divide $B(n)=\binom{2n}{n}$. Its limiting ordinary distribution satisfies

$$
\log d\{n:C_A(n)\ge k\}
=-(\log 2)k^2+(A-\tfrac52)k\log k+O_A(k)
\qquad(k\to\infty).
$$

Consequently the limiting random count $C_A$ has a finite moment $\mathbb E\exp(tC_A^2)$ for $t<\log 2$ and an infinite one for $t>\log 2$. At $t=\log2$ it is finite for $A=1,2$, and infinite for $A\ge3$. These claims concern the limiting law; passage of untruncated exponential-square averages through the integer limit would additionally require uniform integrability.

## Factorial moments

Put $L=\log2$. The one-integer marked prime-size law gives

$$
\mathbb E\binom{C_A}{k}
=\frac1{k!}\int_{\substack{x_i>0\\\sum x_i\le1}}
\prod_{i=1}^k w_A(x_i)\frac{dx_i}{x_i},\qquad
w_A(x)=2^{1-j}\sum_{r=0}^{\min(A-1,j-1)}\binom{j-1}{r},\
j=\lfloor1/x\rfloor.
$$

For each fixed $k$ first keep a fixed lower cutoff on the prime sizes. The single-row marked prime simplex gives the formula there, including independent Haar marks at distinct prime bases. The small-size and repeated-prime $L^k$ estimates for the actual deficiency count then remove the cutoff. They also show the actual counts have this limiting law: the finite truncations have limiting distributions and the omitted part tends to zero in probability. The arithmetic scale limit always precedes $k\to\infty$. [Ford and Konyagin, single-integer carry law and small-prime estimate](https://arxiv.org/abs/1909.03903v2) [Prime-product simplex](../../medium-sieve/README.md) [Full moments and exhaustion](../MomentTails.md)

The binomial sums give $w_A(x)\le C_A' x^{1-A}\exp(-L/x)$ throughout $0<x\le1$. For sufficiently small $x$ a matching lower bound holds with another positive constant depending on $A$, by the $r=A-1$ term and $j\asymp1/x$. This comparison is uniform across reciprocal bands.

## An exponential upper estimate

Multiply the integrand by $\exp(Lk^2(1-\sum_i x_i))\ge1$ on the simplex and extend to the whole product region. This gives

$$
\Pr(C_A\ge k)\le\frac{\exp(Lk^2)}{k!}\left[
C_A' k^{A-1}\int_0^\infty y^{-A}\exp(-Lk(y+1/y))\,dy\right]^k.
$$

The change of variables is $y=kx$. On $1/2\le y\le2$, the identity $y+1/y-2=(y-1)^2/y$ gives a Gaussian integral of order $k^{-1/2}\exp(-2Lk)$. On $y\ge2$ the excess $(y-1)^2/y$ is at least $y/4$, supplying a strictly stronger bound. On $y\le1/2$ substitute $z=1/y$ and use the same estimate against $z^{A-2}$. Thus the logarithm of the upper bound is

$$-Lk^2+(A-\tfrac32)k\log k-\log(k!)+O_A(k),$$

which is the claimed upper estimate by Stirling's formula.

## A lower estimate on nearly equal prime sizes

Select an unordered $k$-tuple of bad primes with

$$
x_i=\frac{1+t_i/\sqrt{k}}{k},\qquad
-1\le t_i\le1,\qquad -\sqrt{k}\le\sum_i t_i\le0.
$$

This region lies inside $\sum x_i\le1$. Its fraction of the cube $[-1,1]^k$ is at least $1/3$: the sum of independent uniform coordinates has variance $k/3$, so Chebyshev bounds the outside of $[-\sqrt{k},\sqrt{k}]$ by $1/3$, and symmetry halves the retained probability. For $k\ge4$, $(1+h)^{-1}\le1-h+2h^2$ on $|h|\le1/2$. Consequently

$$
\sum_i\frac1{x_i}
 =k\sum_i(1+t_i/\sqrt{k})^{-1}
\le k^2+3k.
$$

On this region the lower mark bound gives $\prod_iw_A(x_i)\ge(c_Ak^{A-1})^k\exp(-Lk^2-O_A(k))$. Each measure $dx_i/x_i$ is at least $2\,dt_i/(3\sqrt{k})$. The expected number of selected unordered tuples is thus at least

$$\frac1{k!}(c_A' k^{A-3/2})^k\exp(-Lk^2-O_A(k)).$$

Since the total of all prime sizes is one, at most $\lfloor k/(1-1/\sqrt{k})\rfloor=k+O(\sqrt{k})$ primes of one integer's limiting profile can lie in the selected band. On every outcome the number of eligible unordered tuples is at most $\binom{k+O(\sqrt{k})}{k}=\exp(O(\sqrt{k}\log k))$. A positive count forces $C_A\ge k$. Dividing the preceding expectation by that upper bound and applying Stirling gives the lower estimate with the same first two terms. Finally the moment assertion follows by summing $\big(\exp(tk^2)-\exp(t(k-1)^2)\big)\Pr(C_A\ge k)$ for positive $t$.

## Simultaneous caps at additional rows

Let $\mathcal E$ be any positive-lower-density set of integers, such as the fully paid pairs above. For every fixed finite list of $H$ additional offsets the upper density of the union of their $C_A\ge k$ exceptions is at most $H\,d(C_A\ge k)$. In particular, for $H$ sufficiently large one may retain positive lower density in $\mathcal E$ while imposing $C_A<k$ at every prescribed offset, with

$$
k=\left\lceil\sqrt{\frac{\log H}{\log2}}+
\left(\frac{A-5/2}{4\log2}+\delta\right)\log\log H\right\rceil
$$

for any fixed $\delta>0$. Indeed the two-term estimate gives $H\,d(C_A\ge k)\to0$. For a single additional offset the arithmetic conditioning argument gives a stronger explicit four-prime cap at $A=1$. [Three-site weighted argument](ThirdSite.md)
