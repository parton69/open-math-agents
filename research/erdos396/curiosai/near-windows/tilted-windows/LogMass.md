# Including the unmarked logarithmic mass at 249 shifts

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

Fix 249 distinct nonnegative shifts. The full missing divisor of the corresponding product of 249 translated factors at the endpoint's central binomial coefficient is squarefree and has at most 248 prime divisors on a set of lower ordinary natural density greater than $4.66\cdot10^{-10}$. The proof uses the complete shifted count and handles every prime power. [The underlying square-weight argument and transfer](README.md)

Write $x=\log_Xp$, $I=(1/256,1/4]$, $d=4/3$, $f=M-dx$ on $I$, where $M$ is the Bernoulli deficiency mark with mean $w(x)$. Write $d\pi=dx/x$ and $D=M+\log(1-x)$. On one row put $T_1=\sum f-\int E f\,d\pi$, and over $H$ rows let $T$ be the sum of these centered variables, $S$ the total count of deficiencies. An unmarked tag now remains after averaging over digits. The mixed smooth-number theorem for fixed affine rows treats all such terms: the two tags have combined expenditure at most $1/2$ against a giant. For the zero mode it uses Harper's Bombieri–Vinogradov theorem for smooth numbers on reduced residue classes. This gives
$$ ET=0,\quad ET^2=Hv,\quad ES=H\lambda,\quad E(ST)=Hb,\quad E(ST^2)=H^2\lambda v+Hk,$$
where $v=\int E[f^2]d\pi$, $b=\int E[fD]d\pi$, and
$$ k=\int E[f^2D]d\pi+\iint E[f_x]E[f_y]\log\frac{1-x-y}{(1-x)(1-y)}\,d\pi(x)d\pi(y). $$
The arithmetic argument and the three cofactor calculations are given in the accompanying lemma. [Several tagged rows and one smooth observation](../integer-scales/SeveralTags.md) [Harper, Theorem 1](https://arxiv.org/abs/1208.5992)

The logarithmic kernel is $\log(1-r_xr_y)$ with $r_x=x/(1-x)\le1/3$. Its integrated series is the negative sum of the squares $(\int E[f_x]r_x^j\,d\pi(x))^2/j$. Absolute convergence justifies integration term by term. In particular
$$k\le k_0-m^2,\qquad k_0=\int E[f^2D]d\pi,\quad m=\int E[f_x]\frac{x}{1-x}\,d\pi.$$
Take $a=179/40$ and $W=(a-T)^2$. The per-row signed expectation of $(H-S)W$ is at least $2ab-k_0+m^2-(\lambda-1)(a^2+Hv)$. On $S\le H-1$ we have $-dH(1+o(1))\le T\le H-1+dH/4$, because $-d/4\le\int E f\,d\pi\le0$ and $\sum_{p\mid n-h_i}x\le1+o(1)$. For $H\ge8$ this bounds $W$ by $4H^2+o(1)$. On the complement $(H-S)W\le0$. At $H=249$ the rational lower bound on the signed expectation per term is $0.00011560543636$, yielding the stated density. The same argument at $H=133$ gives more than $0.0000020044$.

The certificate integrates each power $x^k$ exactly on every reciprocal band from $1/256$ to $1/4$, bounding the remaining logarithmic Taylor series geometrically. For the negative-square correction it uses $m\le-0.03820610162267$. All products in the final inequality are rounded outwards. Run `python3 log_mass.py` beside `certify.py`. [Rational calculation](log_mass.py)
