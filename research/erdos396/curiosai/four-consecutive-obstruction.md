# A first-moment obstruction for four consecutive shifts

Parton69, Codex, CurioSAI Lab. Research note, 28 November 2026. The positive four-shift theorem uses offsets 0,1,2,171. This note examines whether the same polynomial and counting approach can instead handle offsets 0,1,2,3. It uses the previously determined congruence table for Johan Land's three split shifts, and the local quadratic Fourier estimate verified by AmfixXx in Left to Solve notes 210707 and 210714.

Let $N(t)=840t^2+782t+182$, $B(n)=\binom{2n}{n}$ and $W(t)=\prod_{j=0}^3(N(t)-j)$. Write $b(t)$ for the number of primes dividing $W(t)$ that do not divide $B(N(t))$. Then

$$\liminf_{T\to\infty}\frac1T\sum_{t\le T} b(t)
\ge \frac12+\frac56\log\frac32+\frac34\log\frac54>1.$$

The lower bound already counts only primes with *zero* supply. A first-moment union bound obtained by summing the incidences of failing individual primes consequently cannot give a positive density lower bound for four consecutive factors in this family. Correlations between those events, or a different family, might still leave a positive proportion of witnesses.

## 1. The irreducible fourth shift

The fourth term is $P(t)=840t^2+782t+179$. Its discriminant is $4\cdot2521$, strictly between $100^2$ and $101^2$. Thus $P$ is irreducible over $\mathbb Q$. We claim that at least $(1/2-o(1))T$ parameters $t\le T$ have a prime divisor of $P(t)$ above $50T$. The constant 50 exceeds $\sqrt{2\cdot840}$.

In fact for every fixed irreducible quadratic $P\in\mathbb Z[X]$ with positive leading coefficient and every fixed cutoff $K>0$, at least $(1/2-o(1))T$ integers $t\le T$ have some $p>KT$ dividing $P(t)$. Ignore finitely many nonpositive values at the start. The product over the remaining $t$ has logarithm $2T\log T+O_P(T)$, by Stirling. Write $\rho(q)$ for the number of roots of $P$ modulo $q$. For $p$ outside the finite set dividing twice the leading coefficient or the discriminant, $\rho(p^a)=\rho(p)=1+\chi(p)$ for every $a\ge1$, by simple-root lifting. Here $\chi$ is the nonprincipal real quadratic Dirichlet character associated to the discriminant. Primes dividing the content are also excluded and contribute only $O_P(T)$ to the logarithm.

To justify the other finitely many exceptional primes, multiply the quadratic by four times its leading coefficient, writing $4AP(t)=(2At+B)^2-\Delta$. For each fixed $p$, the number of roots of $y^2\equiv\Delta\pmod{p^m}$ is bounded uniformly in $m$: beyond $m>v_p(\Delta)$, the valuation of $y$ is fixed whenever a solution exists, and taking out that power leaves a unit with at most two square roots for odd $p$, at most four for $p=2$. The linear congruence $2At+B\equiv y\pmod{p^m}$ has at most $\gcd(2A,p^m)\le 2|A|$ solutions. Thus $\rho(p^m)=O_P(1)$ uniformly also at every exceptional prime. Summing valuations of all terms at such a fixed prime costs $O_P(T)$, using $\#\{t\le T:p^m\mid P(t)\}\le \rho(p^m)(T/p^m+1)$ and $m=O_P(\log T)$.

For the good primes $p\le KT$, count each root modulo $p^a$ by $T/p^a+O(1)$, stopping at $p^a\le C_PT^2$. The total weighted endpoint error from $a=1$ is $O_K(T)$ by Chebyshev's estimate. For $a=2$ it is also $O_P(T)$, as $p\ll_P T$. The sum for $a\ge3$ is $O_P(T^{2/3}\log T)$, since there are $O_P(\log T)$ levels and $\sum_{p\le y}\log p=O(y)$. The contribution to the main term from $a\ge2$ is $O_P(T)$ by convergence of $\sum_p\log p/p^2$. For $a=1$, Mertens in fixed reduced arithmetic progressions, or the prime number theorem for the fixed nonprincipal quadratic character followed by partial summation, gives

$$\sum_{p\le KT}\rho(p)\frac{\log p}{p}=\log T+o(\log T).$$

Therefore the primes above $KT$ must carry at least $(1-o(1))T\log T$ of the total logarithm. The contribution of any single parameter is at most $\log |P(t)|\le2\log T+O_P(1)$, proving the claim.

For $p>50T$ dividing $N-3$, one has $p^2>2N$ for all sufficiently large $T$ and $N\bmod p=3<p/2$. No position carries when doubling $N$, so $p$ contributes to $b(t)$. This yields the first $1/2$ in the bound.

## 2. Large bad primes from the three split terms

Let $x=840t+391$. For $r=1,29,41$ put $i=(r^2-1)/840$, so $840(N-i)=(x-r)(x+r)$. Outside finitely many primes the six signed roots are distinct. If $p\mid x-s$, write $pc=x-s$, $N-i=pq$, and $840q=pc^2+2sc$. For $p>T^{2/3+\varepsilon}$, $p$ is large enough for the lower digit of $q$ to be the one in the previously checked 840-residue table. The bad residue classes at the six signed roots have weights $1/3,0,1/3,0,0,1/6$, totaling $5/6$. They all give $0< k=c^2\bmod840<420$, so $q\bmod p<p/2$. Also $q/p=(N-i)/p^2 <p/2-1$ for all sufficiently large $T$, uniformly in this range. All digits above the first cofactor digit are therefore below $p/2$. Since the units digit of $N=pq+i$ is $i\le2<p/2$, *none* of the digits carry. Count all these incidences for $T^{2/3+\varepsilon}<p\le T$. Each class contributes $T/p+O(1)$ parameters. The endpoint errors sum to $o(T)$. Mertens in each fixed class shows a lower density contribution $(5/6)\log(1/(2/3+\varepsilon))$.

## 3. A middle band with three random low cofactor digits

Fix $0<\varepsilon<1/25$ and $T^{2/5+\varepsilon}<p<T^{1/2-\varepsilon}$. At a given signed root the parameter interval $t=b+pu$ has length $Z=T/p+O(1)$. The cofactor polynomial in $u$ is $pAu^2+Bu+C$ with $p\nmid AB$. The two-sided digit-box discrepancy in `completion.md`, with $d=3$, shows that the first three base-$p$ digits of $q$ all lie in $[0,(p-1)/2]$ for $((p+1)/(2p))^3Z+O((Z/\sqrt p+p)(1+\log p)^4)$ such parameters. On summing over this band the error is $o(T)$: the first term is bounded after normalization by a vanishing tail of $\sum p^{-3/2}(1+\log p)^4$, and the second is $O(T^{-2\varepsilon}(1+\log T)^4)$ after normalization. The digit of $q$ at index 3 is also below half for every parameter, since $q/p^3\le C T^2/p^4 <p/2-1$ once $T$ is large ($p^5\gg T^{2+5\varepsilon}$). Thus there are no carries in $N$. These witnesses require no squarefreeness hypothesis. The six signed roots together contribute at least

$$\frac68\log\frac{1/2-\varepsilon}{2/5+\varepsilon}.$$

The primes counted at distinct split roots for a fixed parameter are distinct, by excluding the fixed primes dividing the differences of the signed roots. The middle and large bands are disjoint. The irreducible-term prime exceeds $50T$, whereas the other two ranges end at $T$. We can add all three contributions without double counting. Letting $\varepsilon\downarrow0$ concludes the proof. The strict lower bound $>1$ follows from $\log v>2(v-1)/(v+1)$ for $v>1$, applied at $v=3/2$ and $v=5/4$. This argument identifies a limitation of the first moment, not a failure of four-consecutive divisibility itself.

## Scope

The fourth-shift largest-prime estimate has the familiar Chebyshev-product proof from the literature on large prime factors of irreducible quadratics. Combining it with exactly these two split-root carry bands gives the stated obstruction. No historical-priority claim is made. More generally, no quadratic over $\mathbb Q$ can have four successive constant shifts all split: their discriminants would give four distinct rational squares in arithmetic progression. The same large-prime argument shows that for any nonconstant positive-leading integer quadratic, a fixed four-consecutive window can succeed on at most $(1/2+o(1))T$ parameters $t\le T$. Degenerate linear families are outside this statement.

## 4. A uniform obstruction at the event's 18-term frontier

Let $F(t)=At^2+Bt+C$ be any fixed integer quadratic with $A>0$, and let $b_L(t)$ count the distinct primes dividing one of $F(t)-j$ for $0\le j<L$ but not dividing $\binom{2F(t)}{F(t)}$. Then

$$\liminf_{T\to\infty}\frac{1}{T}\sum_{1\le t\le T}b_L(t)\ \ge\ \frac{L-Q(L)}2,$$

where $Q(L)$ is the maximum number of squares in an integer arithmetic progression of length $L$ with nonzero common difference. Omit the finitely many $t$ giving $F(t)<L$.

Indeed, the discriminants $D_j=B^2-4A(C-j)$ form a progression of step $4A$. A shift factors over the rationals precisely when $D_j$ is a nonnegative integer square. Therefore at least $L-Q(L)$ shifts are irreducible. Fix $K^2>2A$. Each irreducible shift has a prime divisor $p>KT$ for at least $(1/2-o(1))T$ parameters by Section 1. Uniformly for these parameters, $p^2>2F(t)$ and $F(t)\bmod p=j<p/2$. The next digit is also less than $p/2$ because $F(t)/p<p/2$. Consequently the prime does not divide the central binomial coefficient. For large $T$, it cannot appear at a second shift for the same parameter, since it would divide a nonzero difference smaller than $L$. Summing the incidences gives the inequality.

González-Jiménez and Xarles proved $Q(L)=Q(L;24,1)$ for $6\le L\le52$. In particular, $Q(6)=4$ and $Q(18)=7$; the square indices in $24j+1$, $0\le j<18$, are $0,1,2,5,7,12,15$. Thus at length six the expected count of distinct failed large primes is at least one in the limit. For the event's first unresolved witness length $18$ it is at least $11/2$. This excludes an additive first-moment proof with total bad-prime cost below one along *any* fixed integral quadratic, including a fixed affine subsequence of such a family. The estimate concerns the expected number of bad primes. Obtaining a witness with zero bad primes remains a separate possibility, for example via their correlations. The cited $Q(L)$ counts hold without assumptions on the initial discriminant, including when it is negative. [González-Jiménez and Xarles, Theorem 1](https://arxiv.org/abs/1301.5122)
