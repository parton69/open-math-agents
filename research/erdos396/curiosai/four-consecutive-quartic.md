# A quartic family with a deterministic large-prime bound for four consecutive factors

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 28 November 2026.

Take any integer $v\ge0$, and put
$$t=288v+23,\qquad x=(t^2-109)/12,\qquad N=(x^2-1)/24.$$
Both divisions are exact, since $x=24(288v^2+46v+1)+11$. For every prime $p$ with $p^2>4t^3$,
$$v_p(N(N-1)(N-2)(N-3))\le v_p\binom{2N}{N}.$$
In particular every deficient prime is at most $64N^{3/8}$. The theorem holds at each parameter value. The existence of infinitely many parameters meeting the conditions at every smaller prime remains open in this argument.

The identities below give a low-degree route around the large-prime obstruction for an irreducible quadratic shift documented in the companion note. The Gaussian factorization $((t-u)^2-\Delta)((t+u)^2-\Delta)=(t^2-u^2-\Delta)^2-4u^2\Delta$ suggested considering the cases $u=6,\Delta=73$ of $t^2=u^2+\Delta+2ux$. We selected $t\bmod288$ by checking the sign of the first possible cofactor carry in all four remaining quadratic factors. The following proof uses only those finite identities and elementary Kummer arithmetic.

The consecutive differences of squares $1,25,49$ give the first three shifts. The fourth follows from $(x+6)^2-t^2=x^2-73$. Consequently
$$
\begin{aligned}
24N&=(x-1)(x+1),\\
24(N-1)&=(x-5)(x+5),\\
24(N-2)&=(x-7)(x+7),\\
24(N-3)&=(x+6-t)(x+6+t).
\end{aligned}
$$
Four of the factors split once more. Multiplication by 12 gives $t^2-11^2,t^2-13^2,t^2-7^2,t^2-5^2$ for $x-1,x-5,x+5,x+7$ respectively. Since $t\ge23$ and $p^2>4t^3$ imply $p>t+13$, these linear factors have no multiple of $p$.

Suppose $p\mid N-i$ and set $q=(N-i)/p$. Then $p>24$ and $p$ divides a remaining factor $y$, paired with its complement $z$ in the identities above. Write $y=pc$. We have $24q=pc^2+(z-y)c$, with $0<c$, $y\le t^2$ and $2|z-y|c\le4tc<p$ because $4t^3<p^2$. Since every unit modulo 24 squares to one, $c^2\equiv y^2\pmod {24}$. The complete table is

| $y$ | $y\bmod24$ | $c^2\bmod24$ | $z-y$ |
|---|---|---|---|
| $x+1$ | 12 | 0 | $-2$ |
| $x-7$ | 4 | 16 | $14$ |
| $x+6-t$ | 18 | 12 | $2t$ |
| $x+6+t$ | 16 | 16 | $-2t$ |

Writing $c^2=24b+k$, the correction gives $q=pb+(pk+(z-y)c)/24$. If $k=16$ this lies strictly between $pb+p/2$ and $pb+p$. If $k=12$ the sign is positive, so the same conclusion holds. If $k=0$ the sign is strictly negative and the remainder after reducing modulo $p$ lies above $p/2$. Thus $2(q\bmod p)\ge p$ in all four rows.

The units digit of $N=pq+i$ is $i<p$. The next digit $q\bmod p$ therefore produces a carry when doubling $N$, and Kummer's formula yields $p\mid\binom{2N}{N}$. At the same time $p\nmid q$, so the demand at $N-i$ is exactly one. The other three terms are incongruent to zero modulo $p$. This proves the full product claim. The displayed bound in terms of $N$ follows by $t^2=12x+109\le16x$ and $x^2=24N+1\le25N$, which yield $(4t^3)^4\le64^8N^3$.

The pinned Lean theorem `OMA.QuarticFour.large_prime_safe` formalizes the inequality for the full fourth descending factorial at all positive primes satisfying its hypothesis. All arithmetic identities and the Kummer argument are included in `QuarticFour.lean`.
