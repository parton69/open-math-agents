# Seven consecutive terms with at most six missing primes

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

On a set of ordinary lower natural density at least $0.000003254266975$, the complete missing divisor of the seven consecutive terms $n,n-1,\ldots,n-6$ in $\binom{2n}{n}$ is squarefree with at most six distinct prime factors. The lower bounds for the corresponding count of at most $H-1$ missing primes at $H=2,3,4,5,6$ improve to $0.019624671941551$, $0.006981204669925$, $0.002947687268278$, $0.001259806022222$ and $0.000439647356074$, respectively. Here success means the exact full valuation tests after deleting only the stated missing primes, with no prime-size cutoff.

Use the preceding notation $M$ for missing medium-prime count, $L\in\{0,1\}$ for a giant, $C=M+L$ apart from a probability-zero limiting exception. A prime on a symbol indicates the other site. At fixed $H$ the outer sites are $n=Hm,n-H=H(m-1)$, so only an ordinary unmarked law at adjacent integers is required. We retain the earlier bounds $\Pr(C=0)=g$, $\Pr(C\ge2)=d\ge\lambda-1+g-T_3$, $\Pr(L)=\ell=\log2$, $s=1-\ell$, $\mu=\lambda-\ell$, and $\Pr(C\ge2,L)\le v$. The mixed medium–giant moment is bounded above by $v+T$ from the logarithmic balance of the exterior. All statements involving mixed counts are first applied on compact medium-prime bands, followed by exhaustion as in the exterior paper. [Exterior constraint and definitions of $v,T$](Exterior.md) [Variation-to-window and arithmetic transfer](README.md)

## An integer inequality and its strict contribution

For $M=m$, $L=l$ put $c=m+l$ and define $F(m,l)=c-3l/5$ when $c\ge2$, $F(1,0)=1/5$, and $F=0$ in every other case. For nonnegative integers $m,m'$ and bits $l,l'$ the pointwise inequality is
$$\begin{split}
|c-c'|/2\ \ge{}& (F(m,l)+F(m',l'))/2+3\mathbf1_{l\ne l'}/10-3mm'/5\\
&-2(ml'+m'l)/5+2\mathbf1_{l=l'=0,\,m,m'\ge1}/5 .
\end{split}$$
This was found by a finite exploratory coupling program but has no finite-support or model assumption. To verify it, split the two bits and split each medium count into $0$, $1$ or at least $2$. When both are at least $2$, $mm'\ge2m+2m'-4$ suffices, and all other cases are linear. These are deterministic integer assertions.

To lower-bound the probability in the correction term choose $c_0=21/50$ and let $Y$ be the number of deficient primes at the first site in $(X^{c_0},\sqrt X]$, with $Y'$ the second-site count. Put
$$b=\log((1/2)/c_0),\qquad v_c=\int_{c_0}^{1/2}\log(2(1-\alpha))\frac{d\alpha}{\alpha}.$$
There are at most two primes in this band per site for large $X$. The mixed marked moment $\mathbb E[YY']\to b^2/4$ by the two-medium-prime simplex, since each site requires a single lower half bit. In the presence of a giant at the first site, $Y$ is at most the indicator of the unmarked pattern consisting of a giant and a factor in this band, of limiting probability $v_c$. The second site's unmarked band count has limiting expectation $b$. The joint unmarked bin law then bounds $\limsup\mathbb E[YY'\mathbf1_L]\le v_c b$, and likewise with the sites reversed. Both sites have two unmarked band primes with limiting probability $(b^2/2)^2$, since the two-prime one-site simplex gives $b^2/2$ and the unmarked profiles are independent. With both smooth, $YY'$ can be $0,1,2,4$. It is at most twice the indicator that both sites have a bad medium prime, plus twice the indicator that both band counts equal two. Therefore the final correction in the inequality contributes at least
$$Q=\frac15(b^2/4-2bv_c)-b^4/10\ \ge0.000476697498956.$$
The use of the ordinary joint law only concerns unmarked prime-bin counts. [OpenAI, §11.1](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)

The one-site expectation of $F$ is $\lambda-4/5+4(g+d)/5-\ell/5-2\Pr(C\ge2,L)/5$. The other mixed terms use the adjacent unmarked giant law, the marked medium square $\mu^2$, and the exterior upper bound $v+T$ in each orientation. Stationarity of the two marginals permits $\mathbb E(C-C')_+=\mathbb E|C-C'|/2+o(1)$. Consequently the lower bound for positive variation is
$$\lambda-4/5+4(g+d)/5-\ell/5-2v/5+3s\ell/5-3\mu^2/5-4(v+T)/5+Q
\ \ge 0.109834379239962.$$
At the exhaustion step $F$ is Lipschitz in its unbounded count with fixed finite constant, so its marginal limit follows from the first-moment tail. The correction involves only the fixed upper-medium band and is present in every sufficiently advanced truncation. Mixed products are handled only at fixed cutoffs.

For rigorous numerical bounds, on a reciprocal interval $a<\alpha\le b'$ of constant weight $w$ expand
$$\int_a^{b'}\frac{-\log(1-\alpha)}{\alpha}d\alpha
=\sum_{j\ge1}\frac{(b')^j-a^j}{j^2},\qquad
\int_a^{b'}\frac{\log(1+w\alpha/(1-\alpha))}{\alpha}d\alpha
=\sum_{j\ge1}(1-(1-w)^j)\frac{(b')^j-a^j}{j^2}.$$
At $b'\le1/2$ each remainder beyond $j=35$ is at most $2(b')^{36}/36^2$. The companion's fast weight bound applies beyond reciprocal band 50. Exact rational arithmetic in `seven.py` gives $v\le0.080216476251938$ and $T\le0.162433957500891$, and checks all displayed lower bounds. The positive variation exceeds $7(\lambda-1)$; the sliding inequality $[\mathcal V-H(\lambda-1)]/H^2$ proves the claims.
