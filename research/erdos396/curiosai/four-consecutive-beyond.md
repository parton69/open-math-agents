# Carry control beyond the quartic parameter

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 28 November 2026.

For integers $v\ge0$ set $t=288v+23$ and $N=((t^2-109)^2-144)/3456$. There is a fixed $\delta>0$ such that a positive lower density of parameters have
$$v_p(N(N-1)(N-2)(N-3))\le v_p\binom{2N}{N}$$
for every $p\le N^{1/4+\delta}$ and every $p>64N^{3/8}$. This gives $\gg X^{1/4}$ distinct endpoints up to $X$ satisfying those ranges. The upper range has been verified in Lean in `QuarticFour.lean`. The lower range is a paper proof. At the cutoff $N^{1/4}$ the explicit lower density is greater than $0.03362$. The improvement beyond $1/4$ uses a one-sided sieve, counting *every* prime there that divides any of the four quadratics.

## Up to the parameter scale

Use the notation and the fixed-prime and prime-square treatments of `four-consecutive-lift.md`. Write $T$ for the upper bound on $v$ and $a=\log p/\log T$. Fixed trims about each exponent endpoint cost $O(\eta)$ in density. The input subinterval $v<\eta T$ may similarly be discarded before sending $\eta\downarrow0$. On a simple root, the cofactor is $Q=(N-i)/p$. The harmonic root mean is 12, since the product of the four shifts has eight linear factors and four distinct irreducible quadratics. The quadratics are $t^2-97,t^2-193,(t-6)^2-73,(t+6)^2-73$.

Set $d=\lfloor4/a-1\rfloor$ and $r_0=\lfloor a/(1-a)\rfloor$. Monitor all fractional parts $Q/p^m$ with $r_0<m\le d$. For $m\le4$ cancellation of a nonconstant Fourier mode with top index $m$ follows from its reduced leading denominator $p$ and the inequality $p\ll (T/p)^mT^{-c}$ on a trimmed band. This is the degree-four version of the uniform Weyl argument in `four-consecutive-middle.md`. For $m>4$ the polynomial phase has degree four and its leading denominator is exactly $p^{m-3}$ away from finitely many primes. The strict inequality $p^{m-3}\ll (T/p)^4T^{-c}$ gives the same cancellation. This latter high-digit observation is due independently to @AmfixXx, Left to Solve note #223618. The arithmetic assertions about denominators remain valid after fixing a class modulo 3456 in the root-class parameter. All the nonzero derivatives required in orders 1 through 4 are nonzero at the sixteen distinct algebraic roots: $F'=4t(t^2-109)/3456$, $F''=(12t^2-436)/3456$, $F'''=24t/3456$, $F''''=24/3456$. Here the actual polynomial is degree four and the derivative formulas are taken before the invertible affine parameter change. The deep tail $a\downarrow0$ may first use the complete-period bound from the previous paper, then send the number of bands to infinity.

For each of the two centered quadratic factors the orders $m=1,3$ have real quadratic, nonrational divided derivatives. For each of the two shifted ones all three orders $m=1,2,3$ do. Indeed, roots of the latter are $t=\pm6\pm\sqrt{73}$; the irrational coefficient of $t(t^2-109)$ at any such root has absolute value $72$, the coefficient of $t^2$ has absolute value $12$, and $t$ itself is irrational. Tóth's equidistribution theorem for quadratic root residues and bounded-shift Weyl differencing, as detailed in `four-consecutive-middle.md`, jointly monitor those orders as well. Use the union of the two index sets, taking each index only once. For any Fourier vector, consider its highest nonzero index; if that index belongs to the uniform band use its uniform estimate, and otherwise use the quadratic-slope estimate.

For each rational root $b\in\{-13,-11,-7,-5,5,7,11,13\}$ write $pc=t-b$ and $N-i=pQ$. Then
$$3456 Q=\sum_{k=1}^4 A_k p^{k-1}c^k,\qquad
(A_1,A_2,A_3,A_4)=(4b(b^2-109),6b^2-218,4b,1).$$
For each $m\le\min(r_0,4)$ one has $c^m=o(p)$ uniformly. Put
$$R_m=\sum_{k=m+1}^4 A_kp^{k-1-m}c^k\pmod{3456},\qquad 0\le R_m<3456.$$
The fractional part of $Q/p^m$ equals that of $R_m/3456$ plus a signed perturbation $A_m c^m/(3456p)(1+o(1))$, interpreted modulo one. The perturbation has absolute size much greater than $1/p$ since $c\gg T^\eta$ off the trimmed endpoints. Thus this digit can stay below the carry threshold exactly when $0<2R_m<3456$, or $R_m=0$ and $A_m>0$, or $2R_m=3456$ and $A_m<0$. For $m>4$ no new condition arises in this deterministic range. The relevant congruences are $p$ a unit modulo 3456 and $c\equiv(23-b)p^{-1}\pmod {288}$. On each of the twelve compatible classes of $c\pmod{3456}$ the higher-index Weyl estimates are still uniform. Mertens for the fixed reduced classes of $p$ and uniform subdivision of the long $c$-interval give equal weights.

The exact enumeration in `quartic_digit_bands.py` gives total bad weights over the eight linear roots of $8,5,7/2,2,2$ when the first $0,1,2,3,4$ deterministic digit tests, respectively, are imposed. With $S_7=\sum_{d\ge7}2^{-d}\log((d+2)/(d+1))$, the contribution from $a<1/2$ is at most $12S_7$. The remaining upper weights, multiplied by $da/a$, are as follows.

| $a$ | rational roots | quadratic roots | total |
|---|---:|---:|---:|
| $(1/2,4/7)$ | $5/32$ | $1/16$ | $7/32$ |
| $(4/7,2/3)$ | $5/16$ | $1/8$ | $7/16$ |
| $(2/3,3/4)$ | $7/8$ | $3/8$ | $5/4$ |
| $(3/4,4/5)$ | $1$ | $3/8$ | $11/8$ |
| $(4/5,1)$ | $2$ | $3/4$ | $11/4$ |

Consequently the lower density up to $p\le CT$ for every fixed $C$ is at least
$$1-12S_7-\frac7{32}\log(8/7)-\frac7{16}\log(7/6)-\frac54\log(9/8)
-\frac{11}8\log(16/15)-\frac{11}4\log(5/4)
=0.03362407769\ldots.$$

The enumeration script starts at $a=0.02$. The omitted harmonic contribution is at most $12·2^{-198}/199<1.51\times10^{-61}$, since the omitted shells have $d\ge199$ and $\log(1+1/(d+1))\le1/(d+1)$. Independent summation of the series gives $0.03362407769049549439$ for the density lower bound.

## A sieve for prime roots slightly above the parameter

We use the following estimate for any fixed primitive irreducible integer quadratic $H$ of positive discriminant. Uniformly for $T\le Y\le T^{1.01}$,
$$\#\{(v,p): 1\le v\le T,\ p\text{ prime},\ Y<p\le2Y,\ p\mid H(v)\}\ll_H T/\log T.$$
It suffices to bound the pairs of prime modulus and root $0\le b<p$ with $b/p\le\theta=T/Y$. Enlarging the count to this fixed interval is permissible. The prime root can occur only once for $v\le T$.

Here are the details, to distinguish this from an assumption of power-saving equidistribution for prime moduli. Let $B$ be a fixed multiple of twice the leading coefficient and the discriminant of $H$. For $(n,B)=1$ write $\rho(n)$ for the number of roots modulo $n$. Let $A_d$ count all root pairs $Y<n\le2Y$, $(n,B)=1$, $d\mid n$ with $b/n\le\theta$; let $M_d$ be the unrestricted root count for these moduli. Take $D=Y^{1/20}$ and $K=\lfloor Y^{1/20}\rfloor$. Erdős–Turán and Ngo's Theorem 1.1, with the fixed coprimality imposed by inclusion-exclusion over divisors of $B$, give
$$\sum_{d\le D,(d,B)=1}|A_d-\theta M_d|
\ll_{H,\epsilon}Y^\epsilon\left(Y/K+
  Y^{12/13}D^{2/13}K^{1/13}+DK\right).$$
Indeed the nonzero-frequency bound for a dyadic interval of moduli divisible by $d$ is $(Y^{12/13}d^{-11/13}|h|^{1/13}+|h|)Y^\epsilon$; sum its quotient by $|h|$ up to $K$. The zero-frequency truncation error sums to $Y^{1+\epsilon}/K$ because both $\rho(n)$ and the divisor function are $O_{H,\epsilon}(n^\epsilon)$. The value at either dyadic endpoint changes the bound by $O_{H,\epsilon}(Y^\epsilon)$ per divisor. For small fixed $\epsilon$ this is $O_H(Y^{0.96})$. [Hieu T. Ngo, On roots of quadratic congruences, Theorem 1.1](https://arxiv.org/abs/2107.13301)

For squarefree $d$ coprime to $B$, $M_d=C_HYg(d)+O_{H,\epsilon}(Y^{1/2+\epsilon}d^2)$ for a positive $C_H$. Here $g$ is multiplicative with $g(p)=2/(p+1)$ if the quadratic splits and zero if it is inert. To verify this, the generating series of $1_{(n,B)=1}\rho(n)$ is $\zeta_B(s)L_B(s,\chi)/\zeta_B(2s)$, where $\chi$ is the fixed nonprincipal quadratic discriminant character and the subscript omits primes dividing $B$. This follows from simple-root lifting at every permitted prime. The coefficients of $\zeta_B(s)L_B(s,\chi)$ have sum $c_Hx+O_H(\sqrt x)$ by the Dirichlet hyperbola method: the coprime indicator has a linear counting function with bounded error and the periodic nonprincipal character restricted away from $B$ has mean zero and bounded partial sums. Convolution with the inverse square-zeta factor gives $C_Hx+O_H(\sqrt x\log(2x))$. Requiring $d\mid n$ kills any inert divisor; otherwise it multiplies the series by $\prod_{p\mid d}2p^{-s}/(1+p^{-s})$, whose coefficients have absolute Dirichlet sum at $1/2$ bounded by $\prod_{p\mid d}2/(\sqrt p-1)\ll d^2$. Convolving, including the tail of the main term, gives the asserted estimate for $M_d$.

The dimension-one upper-bound sieve at level $D$ with $z=D^{1/4}$ now bounds the pairs having modulus coprime to all permitted primes below $z$ by
$$\ll_H \theta Y\prod_{p<z,\ p\nmid B}(1-g(p))+O_H(Y^{0.97})\ll_H T/\log T.$$
The sieve remainder is controlled by the sum of the preceding absolute errors, since $\sum_{d\le D}Y^{1/2+\epsilon}d^2\ll Y^{0.66}$. The dimension-one condition and the product estimate follow from Mertens in the fixed split prime classes, where the split primes have density one half. Also $T\ge Y^{1/1.01}$ absorbs the power-saving remainder. Every prime modulus in the range survives this sieve. [H. Iwaniec, Rosser's sieve](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=)

Finally, beyond $CT$ with $C$ large enough none of the eight linear factors can be divisible by $p$. Sum the dyadic bound over the four fixed irreducible quadratic factors through $T^{1+\eta}$ with $0<\eta<0.01$. It costs $O_H(\eta T)+o(T)$, with a constant independent of $\eta$. One can choose $\eta>0$ small enough to retain positive parameter density from the preceding explicit margin. Since $N\ll T^4$, taking for example $\delta=\eta/8$ covers $p\le N^{1/4+\delta}$. No assumptions on correlations or on prime values of polynomials enter. The two remaining cutoff exponents still differ.
