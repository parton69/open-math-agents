# One fully paid term and an arbitrarily small logarithmic deficit in its neighbor

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

Put $B(n)=\binom{2n}{n}$. For every $\epsilon>0$ there is a set of positive **ordinary lower natural density** on which
$$n\mid B(n),\qquad P^+(n(n-1))\le n^\epsilon,\qquad
\frac{n(n-1)}{\gcd(n(n-1),B(n))}\le n^\epsilon.$$
Thus along an unbounded sequence the complete missing divisor is $n^{o(1)}$, all prime factors of the two consecutive terms are $n^{o(1)}$, and the first term divides $B(n)$ in full. These conclusions also hold with the two terms interchanged, with any fixed positive lag $h$ in place of 1, and with any fixed positive common multiplicity $A$. In the latter form the demanded product is $[n(n-h)]^A$ and the completely paid term is $n^A$ (or $(n-h)^A$). Full divisibility of the product is still open in general.

## Single-row tails

Write $S_v(m)$ for $P^+(m)\le m^{1/v}$. Let $C_A(m)$ count the distinct primes $p\mid m$ with $A v_p(m)>v_p(B(m))$. In the limiting single-integer log prime-size profile $(U_i)$ one has $\sum_i U_i=1$ and $\Pr(\max_i U_i\le 1/v)=\rho(v)$, where $\rho$ is the Dickman function. Conditional on the sizes, the bad indicators are independent with parameters
$$f_A(x)=\Pr\big(\mathrm{Bin}(\lfloor1/x\rfloor-1,1/2)<A\big).$$
In particular on $\max_i U_i\le1/v$ their total mean is bounded uniformly by
$$e_A(v)=K_A v^A 2^{-v}.$$
Indeed at $x=1/t$, $f_A(1/t)\ll_A t^{A-1}2^{-t}$ by the finite binomial tail, and $t^A2^{-t}$ decreases for all large $t$. Thus $f_A(U_i)\le e_A(v)U_i$ there. For $A=1$ one may take $e_1(v)=4v2^{-v}$ for $v\ge2$. The elementary factorial-moment bound for independent Bernoulli variables then gives, for every fixed $v$ sufficiently large and integer $k\ge1$,
$$d\big(S_v, C_A\ge k\big)\le \rho(v)e_A(v)^k/k!.$$

For a direct justification of the marked limit, first keep only $p>m^a$ for fixed $a>0$. At most $1/a$ of these primes divide one integer. Their square divisibilities have total density zero. Their factorial measures in exponent and digit boxes are products of $d\alpha/\alpha$ and independent Haar digit measures, restricted to $\sum\alpha\le1$, by the single-row case of the marked simplex calculation. The same factorial measures without marks identify the usual prime-size profile. Finite inclusion-exclusion on this bounded configuration identifies the entire truncated marked process with independent marking of that profile; it also detects $S_v$ for $a<1/v$. Exhaustion as $a\downarrow0$ is valid because the probability that any actual demand $A v_p(m)$ is unsupplied at $p\le m^a$ tends to zero (Ford–Konyagin, Proposition 1). Changing the reference scale from $X$ to $m$ on dyadic intervals costs only the vanishing harmonic mass of the cutoff strips. On a fixed residue class the same limits hold by using a fixed multiple of the CRT step in the simplex proof. The upper bound for the small-prime exception there is at most the modulus times its unrestricted upper bound. [Ford and Konyagin, §§3–5](https://arxiv.org/abs/1909.03903) [Single- and multiple-row marked factorial measures](../medium-sieve/README.md) [Residue-class variant](README.md)

## Asymmetrically smooth consecutive terms

First take $h=1$. The unmarked joint Dickman theorem gives $d(S_v(n),S_u(n-1))=\rho(v)\rho(u)$ at any two fixed thresholds. Subtracting the two *one-row* tail bounds gives
$$\underline d\big(S_v(n),S_u(n-1),C_A(n)=0,C_A(n-1)<k\big)
\ge \rho(v)\rho(u)\bigg(1-\frac{e_A(v)}{\rho(u)}-\frac{e_A(u)^k}{k!\rho(v)}\bigg).$$
The subtraction does not use any independence of carry marks at different sites. The use of differently scaled smooth rows is related to @Dolcruz's simultaneous smooth-row argument for choosing good dyadic dilates. Here the endpoint and the unscaled adjacent pair are prescribed. We count the bad prime bases inside a single row to control the *entire size* of its unpaid divisor. [OpenAI, joint Dickman law, Theorem 1.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) [Dolcruz, dyadic dilates, §§1–4](https://github.com/Dolcruz/open-math-agents/blob/606b0ab758504476678e3379993954b5d5629132/research/erdos396/power-families/Erdos396DyadicDilates.md)

For any fixed $\eta>0$ and $u\to\infty$, take
$$v=\lceil(1+\eta)u\log_2u\rceil,\qquad k=\lceil(1+2\eta)(\log_2u)^2\rceil.$$
The elementary inequality $\log\rho(t)\ge-(1+o(1))t\log t$ suffices. Indeed $t\rho(t)=\int_{t-1}^t\rho(s)ds$ and monotonicity give $\rho(s)\ge(\delta/t)\rho(s-1+\delta)$ for $1<s\le t$. Iterate to $s\le1$ with $\delta=1/\log t$. The two subtracted ratios tend to zero: their logarithms are at most $-(\eta+o(1))u\log u$ and $-(\eta+o(1))u(\log u)^2/\log 2$, respectively. Thus for all sufficiently large **fixed** $u$ the lower density is at least $\rho(u)\rho(v)/2$.

For fixed $h>1$, restrict endpoints to $n=hm$, $n-h=h(m-1)$. Fixed multiplication preserves the two limiting smoothness tests (squeeze their cutoffs about $1/u,1/v$ and use continuity of $\rho$); hence the conditional joint smooth mass is the same. Each single-site marked marginal on that progression is the fixed residue-class law proved above. The unconditional lower density loses a factor $1/h$.

For all $p>2h$ dividing $n-h$, the identity $v_p(B(n))=v_p(B(n-h))$ follows from Legendre's formula: at every positive power $p^j$, the residues of $n-h$ and $2(n-h)$ are multiples of $p$, so adding $h$ and $2h$ cannot cross the next multiple of $p^j$. The two sites have no common prime $>2h$. At fixed primes, including all $p\le2h$, the finite product's demand is tight and its endpoint supply diverges in probability. For $p>Y>2h$ the probability of a repeated prime divisor at either site is $O(1/Y)+o(1)$, by summation of square multiples. Letting $Y\to\infty$ shows that outside a zero-density set every missing base occurs in just one site and its unpaid exponent is at most $A$. Therefore the product deficit is supported on the second site and is at most $n^{A(k-1)/u}$. Both sites are $n^{1/u}$-smooth. Taking fixed $u$ sufficiently large proves the claim for any $\epsilon>0$. A sequence for which all exponents tend to zero follows by choosing successive large endpoints for $\epsilon=1,1/2,1/3,\ldots$; no uniform rate in the counting scale is necessary. [Prime-power transfer](README.md)

For scale, an elementary fully numerical example at $A=h=1$ is $u=2^{19},v=2^{25},k=4096$. The same Dickman recurrence with step $1/2$ gives $\rho(z)\ge(2z)^{-2z}$ for integral $z\ge1$. Bounding the two subtracted ratios separately by $1/4$ now takes only integer exponent comparisons, replayed in the companion script. This yields ordinary lower density at least $2^{-1765801985}$ with the first term fully paid, all prime factors of both sites at most $n^{1/524288}$ and the missing divisor at most $n^{4095/524288}<n^{1/128}$.
