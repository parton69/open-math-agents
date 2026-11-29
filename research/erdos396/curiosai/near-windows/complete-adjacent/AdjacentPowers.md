# Extra powers of both consecutive factors at the upper endpoint

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Fix positive integers $A,B$ and a real $\eta<1/4$. There is an $\varepsilon>0$ and a set of positive ordinary lower natural density of integers $n$ with the following property. Put $m=n-1$ and let $D$ be the entire $m^\varepsilon$-smooth part of $m$, retaining its prime multiplicities. Then

$$
D\ge m^\eta,\qquad n^A\, m\, D^{B-1}\mid\binom{2n}{n}.
$$

In particular, with $A=B=2$, one can take $\varepsilon=1/15$, $\eta=249/1000$, and lower ordinary density greater than $2^{-208}$. The whole lower term and every small-prime contribution to its square are paid, alongside the entire square of the upper term. The $D$-factor supplies at least $24.9$ percent of the lower term's logarithmic mass. The argument refines the two-term full-divisibility estimate by selecting more prime factors numerically smaller than the two used there. [Full adjacent theorem, conditional factorial moments and exact endpoint transfer](CompleteAdjacent.md)

## Arbitrary exponents

Use the notation and conditional moment laws of the adjacent theorem. For a simple prime of size $x$, set

$$
w_J(x)=\Pr\{\operatorname{Bin}(\lfloor 1/x\rfloor-1,1/2)<J\},
\qquad \mu_4=\int_0^{1/4}w_1(x)\frac{dx}{x}.
$$

These are the limiting single-site probabilities of failure at power $J$. In particular $\mu_4<0.047868$ and $\rho(3)>0.04859$, with a strict gap. Select numbers $0<c_1<c_2<1/4$ so close to $1/4$ that $c_1>\eta$ and $\rho(4(1-c_1))-\mu_4$ is positive, say greater than $\xi$. For a large fixed integer $k$, use the nonnegative weight

$$W=\binom{\#\{p\mid m:\ c_1/k<\log_Xp\le c_2/k\}}{k}.$$

Its one-site mean is $M=(\log(c_2/c_1))^k/k!>0$, and the weight has a fixed upper bound. Choose $\varepsilon>0$ so small that

$$
\int_0^\varepsilon (w_B(x)-w_1(x))\,\frac{dx}{x}<\xi/4.
$$

This is possible since the reciprocal-band binomial tails decay geometrically. Choose $k$ so large that $c_2/k<\varepsilon$ and $k\sup_{x\le c_2/k}w_B(x)<\xi/4$. These two choices fix the weight. When $W>0$, the product of its $k$ selected primes exceeds $X^{c_1}$ and divides $D$, after trimming the physical cutoff boundary. Consequently $D\ge m^\eta$ for all sufficiently large endpoints with $W>0$.

Condition on $S_v(n)$. The weighted mass of $S_4(m)$ is at least $M\rho(4(1-c_1))$ by the ordinary unmarked consecutive profile law and the one-site tagged cofactor formula. To bound the weighted probability of a failure on $S_4(m)$, count every deficient base at its assigned power, using power $B$ at size up to $\varepsilon$ and power one on $(\varepsilon,1/4]$. In the expansion with $W$, a prime distinct from the $k$ selected ones gives $M$ times

$$\mu_4+\int_0^\varepsilon(w_B-w_1)\,dx/x.$$

The coincidences with weight primes contribute at most $M k\sup_{x\le c_2/k}w_B(x)$. All these conditional means equal their unconditional one-site values by the half-budget Kátai theorem because $c_2+1/4<1/2$. The genuine repeated-prime and very-small-prime terms follow by the first-moment exhaustion for the largest prescribed power. Thus the weighted lower row has positive conditional successful mass, at least $M\xi/2$. At the upper row the conditional loss is $O_A(v^A2^{-v})$. Multiplying by the fixed supremum of $W$ and choosing $v$ sufficiently large preserves positive mass. The pointwise weighted union bound, the endpoint transfer, and dyadic summation finish the result. [Half-budget conditional moments](../Katai.md) [Full-power tails](../MomentTails.md)

## Explicit double-square contribution

Take $v=25$, $\varepsilon=1/15$, and let $W$ select five distinct primes of sizes in

$$I=(499/10000,4999/100000].$$

Their total is between $0.2495$ and $0.24995$, and their combined exponent together with an additional bad prime of size at most $1/4$ is strictly below $1/2$. The weight is at most $\binom{20}{5}$ for all sufficiently large $X$, and its one-site mean is $M=(\log(\sup I/\inf I))^5/5!$. The conditional weighted $S_4$ mass is at least $M\rho(3.002)$.

The extra marked intensity for all simple primes up to $X^{1/15}$ is

$$\sum_{j\ge15}(j-1)2^{1-j}\log(1+1/j)<0.000110937.$$

Each selected prime lies in band $j=20$ and is asked to pay power two, giving five coincidences of total relative cost $5\cdot20/2^{19}$. On the upper $S_{25}$ row, the conditional mean number of deficient bases for $n^2$ is at most $25\cdot26/2^{24}$. Indeed $w_2(x)=j2^{1-j}$ on band $j$ and $w_2(x)/x\le j(j+1)2^{1-j}$, decreasing for $j\ge25$. The peeled theorem factors this upper-row cost from $W$ because $2\cdot0.24995+1/25<1$.

The full lower density obtained is at least

$$
\frac{\rho(25)M}{\binom{20}{5}}\!
\left(\rho(3.002)-\mu_4-\int_0^{1/15}(w_2-w_1)\frac{dx}{x}
-\frac{100}{2^{19}}-\frac{650}{2^{24}}\right).
$$

An exact rational certificate gives a bracket exceeding $0.0001860148$ and an endpoint density greater than $3.1320\cdot10^{-63}>2^{-208}$. It bounds the reciprocal-band logarithms by the positive atanh series and the Dickman values from below by monotone grid recurrence. [Rational verifier](adjacent_powers.py)

The pure-power endpoint transfer used in the adjacent proof also handles this mixed divisor directly: it divides $B(m)$ at its own row and divides a power of $m$, so it is coprime to $n$. At odd primes dividing $m$ the binomial valuation agrees at $m$ and $n$, and at $2$ it can only increase when $m$ is even and $n=m+1$. For any fixed gap $h$, using the endpoints $n=ht$ and $n-h=h(t-1)$ gives the corresponding positive-density assertion; the finite primes dividing the fixed gap have tight demand. The orientation may also be reversed.
