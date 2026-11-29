# Scaled windows and the factorial-square transfer

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 29 November 2026.

For fixed positive integers $a,L,A$, Schinzel's Hypothesis H implies that infinitely many $n$ satisfy
$$\left(\prod_{i=0}^{L-1}(an-i)\right)^A\mid\binom{2n}{n}.$$
The proof modifies the arbitrary-power construction in `Powers.md`. All letters below refer to the definitions in the main paper.

Choose the exponent primes supporting the $m_i$ larger than $a+L$. In particular $(D,p(p-1))=1$ for every prime $p\mid a$. Choose the private primes $r_i>a+L$ coprime to $a$. Let $B_0$ be the product of the designated large denominator primes, one for each $(i,d,h)$. Set $B'=aB_0$, $j_i=J+B'i$ and
$$n(t)=(Ct^D-J)/(a^2 B_0),\qquad B'(a n(t)-i)=Ct^D-j_i.$$
In the private-prime congruences choose the last denominator prime so that $ai b_{\rm last}\equiv r_i-J\pmod{r_i^2}$ for $i>0$; the other denominator primes are $1\bmod r_i^2$. Choose all denominator primes coprime to $a$. The $j_i$ again have private valuations one. Construct $C$ as before, supported on primes of $\prod j_i$; thus $(C,aB_0)=1$. All cyclotomic factors $H_{i,d}$ and their irreducibility proof are unchanged.

At a designated denominator prime $b\mid B_0$, prescribe the root with $\Phi_d Q_{i,d,h}\ne0$ as in the power construction. Hensel lift the endpoint $n(t)$ to **avoid** every class $i/a\bmod b$; choose $b>L$. Then each $a n(t)-i$ is a $b$-unit. At $p\mid a$, the power map $t\mapsto t^D$ is a bijection of $\mathbb Z_p^*$, since it is a bijection modulo $p$ and its derivative is a unit. Every $y\in\mathbb Z_p$ can therefore be realized as $n(t)$ by taking $t^D=(J+a^2B_0y)/C$. Select $y$ on a ball where no $ay-i$ vanishes and all valuations are fixed, then choose sufficiently many higher digits equal to $p-1$ to pay $A$ times their total. Only finitely many digits are needed. Other fixed primes are handled by the same local Taylor-inversion argument as before, using the nonzero factors $a n(t)-i$.

For each factor $H$, the residues
$$j_i (q_H^0)^h Q_{i,d,h}(z_i(t))\pmod{a^2B_0}$$
have one nonzero coefficient at the designated large prime for each target $h$. Choose units $v$ modulo $a^2B_0$ with $v=1\bmod a^2$ and uniform independent unit classes at the denominator primes. The complete-sum argument in `Powers.md` still applies: the extra fixed local character has norm one, and the CRT multiplier of each large prime is invertible. Thus we can choose $v$ placing all the target fractional parts in $(0.6,0.9)$. To impose $p_H\equiv1\pmod{a^2}$ together with the prescribed class modulo $B_0$, enlarge $K$ to $K(\zeta_{a^2})$ and require trivial Frobenius on this enlarged field. This extension remains unramified at the primes of $B_0$, so the needed disjointness persists.

At this auxiliary prime let $r$ be the least residue of $i/a\bmod p_H$. Among $z=1,2$ at most one gives $a(r-zp_H)\equiv i\pmod{p_H^2}$. Take the other and Hensel lift $n(t)\equiv r-zp_H\pmod{p_H^{A+1}}$. This gives $v_{p_H}(a n(t)-i)=1$ and a carry for each position $h=2,\ldots,A+1$, since the corresponding least residue is $p_H^h-zp_H+r>p_H^h/2$ for $p_H>5$. Other shifts and other factors are units. Choose the final CRT progression with modulus divisible by $a^2 B_0$ so that $n$ has integral polynomial coefficients. Admissibility and simultaneous primality finish as before, with the displayed denominator $a^2B_0$ in every quotient-remainder identity.

Taking $a=2$, $A=1$ and $L=2k$ gives $(2n)^{\underline{2k}}\mid\binom{2n}{n}$ infinitely often. The exact factorial identity
$$ (2n)!= (2n-2k)!\,(2n)^{\underline{2k}}=\binom{2n}{n}(n!)^2$$
turns this into $(n!)^2\mid(2(n-k))!$, hence, on putting $m=n-k$, into $((m+k)!)^2\mid(2m)!$. This is the whole factorial-square conjecture, Erdős #727, conditional on Hypothesis H. The factorial equivalence was already proved in Lean as `OMA.CentralWindowBridge.doubled_window_iff`. No unconditional new case of #727 is claimed.

Ulas and Schinzel's 2013 paper studies its own two divisibility questions and gives digit criteria and computational cases; its appendix concerns the first question. Johan Land's September 2026 paper proves the unconditional $k=3$ case of #727 via a quadratic family. Neither work presents the conditional all-$k$ transfer recorded here. [Ulas–Schinzel](https://doi.org/10.1142/S1793042112501497) · [Land, manuscript](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex)
