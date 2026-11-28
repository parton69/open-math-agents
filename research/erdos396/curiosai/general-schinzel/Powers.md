# An arbitrary fixed power of the whole window

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 28–29 November 2026.

**Conditional strengthening.** For any positive integers $L,A$, Schinzel's Hypothesis H implies infinitely many $n$ with
$$\left(\prod_{i=0}^{L-1}(n-i)\right)^A\mid \binom{2n}{n}.$$
Here the primes in the normalized tuple still occur once in the window. We force $A$ distinct carries for each. This is a paper extension of the argument in README.md.

Choose the same pairwise coprime odd squarefree $m_i$, now with $(A+1)\varphi(m_i)<m_i$, and use the same definitions $D,e_i,J,j_i,C,a_i,n,z_i,H_{i,d}$. For each $h=2,\ldots,A+1$ and every $d\mid m_i$ write
$$X^{m_i}=Q_{i,d,h}(X)\Phi_d(X)^h+R_{i,d,h}(X),\qquad\deg R_{i,d,h}<h\varphi(d).$$
The quotient is monic and nonzero. Put a different sufficiently large denominator prime $b_{i,d,h}\equiv1\pmod D$ at each triple, and take $B$ to be their product. Choose every prime except the last congruent to 1 modulo all private-prime squares and the last in the required classes, as in section 1 of the main paper. Each such prime can be chosen larger than any specified bound depending on $L,A,(m_i)$ alone.

At the prime indexed by $(i,d,h)$ choose $z_i$ among the $m_i$th roots of unity where both $\Phi_d$ and $Q_{i,d,h}$ are nonzero. There are exactly $m_i-\varphi(d)$ roots left after excluding $\Phi_d$; also
$$\deg Q_{i,d,h}=m_i-h\varphi(d)<m_i-\varphi(d).$$
Thus there is a permitted choice in the finite field, without a resultant exception. Choose the other $z_\ell$ arbitrarily among their $m_\ell$th roots. Section 3 of the main proof realizes all these choices by one $t$ at that prime. Lift modulo $b_{i,d,h}^2$ to avoid all fixed demands as before. At every other prime of the finite set $S$, use the local argument of section 4 and require $A$ times the demand in carry positions. The splitting field $K$ remains unramified at every denominator prime, and the inertia groups at all primes of $B$ generate $\operatorname{Gal}(\mathbb Q(\zeta_B)/\mathbb Q)$.

Fix one factor $H=H_{i,d}$ and write $q_H^0$ for its fixed $S$-part. For the $A$ target exponents set
$$a_h=j_i(q_H^0)^hQ_{i,d,h}(z_i(t))\pmod B,\qquad 2\le h\le A+1.$$
For each $h$ the coefficient $a_h$ is nonzero at its designated prime, where $H$ and hence $q_H^0$ are units. Other denominator primes may divide $q_H^0$. We show that there is one unit $v\pmod B$ for which **all** least residues $a_h v^h\bmod B$ lie in $(0.6B,0.9B)$.

Here is a uniform elementary estimate. Let $c$ be a nonzero fixed integral Fourier vector of length $A$. Averaging $e_B(\sum_h c_h a_h v^h)$ over all units $v\bmod B$, CRT factors the average into averages over $\mathbb F_b^*$ at denominator primes. Take an $h$ with $c_h\ne0$. Provided the least denominator prime exceeds $\max|c_h|$ and $A+1$, the phase at $b=b_{i,d,h}$ is nonconstant: its degree-$h$ coefficient is nonzero, even after the invertible CRT character multiplier. A polynomial $F$ of degree $s<p$ over $\mathbb F_p$ of positive degree has normalized additive sum $O_A(p^{-1/2^A})$ for $s\le A+1$, uniformly in its coefficients. Indeed, after $s-1$ complete Cauchy–Schwarz differences the remaining linear coefficient is $s!\operatorname{lc}(F)\prod_{j=1}^{s-1}u_j$. The inner complete linear sum vanishes unless some $u_j=0$, an event of probability at most $(s-1)/p$. Omitting the zero value of $v$ costs $O(1/p)$. All remaining CRT factors have norm at most one. Hence each fixed nonzero Fourier coefficient tends uniformly to zero as the least denominator prime increases, independently of the unknown $a_h$.

For clarity this gives a bound on the primes *before* $C$ or the local $a_h$ are known. Take a continuous nonnegative nonzero periodic function supported inside $(0.6,0.9)^A$ and approximate it uniformly within one quarter of its integral by a trigonometric polynomial. Its finitely many nonconstant Fourier modes have the preceding uniform estimates. Their weighted errors total less than one quarter of the integral once the denominator primes exceed a constant depending only on the chosen polynomial and $A$. The resulting average of the function is positive for every permissible coefficient array. This gives the required $v$ separately for every $H$.

Apply Chebotarev to choose a separate large prime $p_H\equiv v\pmod B$ splitting completely in $K$. At its simple root of $H$, lift the endpoint by the unit derivative so that
$$n(t)\equiv i-p_H\pmod{p_H^{A+1}}.$$
This fixes exactly one unit of valuation in the descending product and supplies $A$ Kummer carries at positions $2,\ldots,A+1$. A residue at position $h$ equals $p_H^h-p_H+i$, which is at least $p_H^h/2$. Other shifts and other factors are units there. Complete the CRT progression and admissibility proof unchanged with $q_H=q_H^0p_H$.

When all $P_H=H/q_H$ are prime at a sufficiently large parameter, for every $h=2,\ldots,A+1$ the quotient calculation from section 5 gives
$$\frac{n}{P_H^h}=\frac{j_i q_H^hQ_{i,d,h}(z_i)}B+o(1).$$
The first term always has fractional part in $(0.6,0.9)$ on the progression. Each variable prime therefore supplies $A$ distinct carries. At all fixed primes we have already ensured $A$ times the exact demand. Applying Hypothesis H proves the displayed divisibility.
