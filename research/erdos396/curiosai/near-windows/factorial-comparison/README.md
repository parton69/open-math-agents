# The two-extra-factor factorial-square event has positive lower ordinary density

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. 29 November 2026.

The lower natural density of the integers $m$ satisfying $((m+2)!)^2\mid(2m)!$ exceeds $2^{-63}$. Apply the complete adjacent-pair theorem at $n=m+2$ and the fixed-window density comparison recorded previously by Plasma AI. Below we sharpen its density-zero exception to a power saving and give the exact growth exponent of each exceptional local test for $k=2$. Earlier proofs of infinitude for $k=2,3$ use polynomial families, which by themselves have zero density among all integers $m$. [Complete adjacent-pair estimate](../complete-adjacent/README.md) · [Plasma AI's fixed-window comparison and proof](https://erdosproblems.ai/wiki/theory/number_theory/L23_central_binomial_product_density/_proof) · [Johan Land's manuscript and formalization](https://github.com/beetree/math_erdos_727) · [Rexyysilent's two-factor construction](https://gist.github.com/Rexyysilent/55c6f58e3a8b349ef720604ce5042ff2)

Write $Q_k(m)=\prod_{j=1}^k(m+j)$ and $B(m)=\binom{2m}{m}$. Let $S_k$ be the factorial-square event at $m$ and $T_k$ the event $Q_k(m)\mid B(m+k)$. Cancellation converts $S_k$ exactly to $Q_k(m)^2\mid B(m)$. The recurrence
$$Q_k(m)B(m+k)=2^k\prod_{j=1}^k(2m+2j-1)B(m)$$
shows that $S_k\subseteq T_k$. At every $p>2k$ the two local tests agree, since if $p\mid m+i$ then none of the odd factors is divisible by $p$. The Lean file checks both the factorial cancellation and this primewise equivalence for every $m>0,k,p$ with $p>2k$, using the earlier signed transport theorem. [Lean proof](FactorialTransfer.lean) · [Signed transport dependency](../../dilated/DilatedWindow.lean)

## Counting the fixed exceptional primes

Fix $k\ge1$ and a prime $p$. Put $\Lambda_2=(1+\sqrt5)/2$ and, for odd $p=2h+1$, put $\Lambda_p=(h+\sqrt{h^2+4p})/2$. Write $\alpha_p=\log_p\Lambda_p<1$. The number of $1\le m\le X$ for which the $p$-part of $Q_k(m)^2$ fails to divide $B(m)$ is $O_{p,k}(X^{\alpha_p})$. In fact it is of order $X^{\alpha_p}$. The corresponding bound on the full difference is
$$\#((T_k\setminus S_k)\cap[1,X])=O_k(X^{\max_{p\le2k}\alpha_p}).$$
For $k=2$ the exponent is $\log_3((1+\sqrt{13})/2)$. Each of the two separate local mismatches at $p=2,3$ attains its respective exponent.

Take $X=p^L$ initially, counting $0\le m<p^L$. Choose a constant $a_0$ so that $p^{a_0}>2k$. If all $v_p(m+i)<a_0$, a failure requires at most $2ka_0$ Kummer carries in $m+m$. All but this bounded number of the digits must belong to the lower $\lceil p/2\rceil$ digits. The count is $O_{p,k}(L^{2ka_0}\lceil p/2\rceil^L)$, absorbed by $O_{p,k}(\Lambda_p^L)$. Otherwise exactly one $i$ satisfies $a=v_p(m+i)\ge a_0$. Then
$$m=p^a t+(p^a-i),\qquad t=(m+i)/p^a-1,\qquad t\not\equiv p-1\pmod p.$$
The valuations of all other terms equal $v_p(j-i)$ and sum to a fixed $b$. The top digits of $p^a-i$ are all $p-1$, so its first $a$ doubling digits generate $a-c$ carries for a constant $c=c_{p,i}$, and leave an incoming carry one for the digits of $t$. Increase $a_0$ by one if necessary. Write $C(t;1)$ for the high carries when doubling this base-$p$ word with incoming one. The forward-square failure is exactly $C(t;1)<a+c+2b$.

The length $l$ of the padded high word is $L-a$. The condition becomes $l+C(t;1)<L+c+2b$. For a fixed $L$ its length determines $a$, so counting words of every length up to that cost counts all such $m$. The at most $k$ integers near the upper endpoint for which $m+i\ge p^L$ can also be included at $O_k(1)$ cost.

## The digit-generating function

Give each digit weight one if it generates no carry and two if it generates a carry. Let $F_e(z)$ count finite words by total weight when the incoming carry is $e$, including the empty word. At $p=2$ both rows of the transfer matrix are $(z,z^2)$, so $F_0=F_1=(1-z-z^2)^{-1}$. At $p=2h+1$ the rows are $((h+1)z,h z^2)$ and $(h z,(h+1)z^2)$. Solving the two equations with empty-word term one gives
$$F_0(z)=\frac{1+z}{1-hz-pz^2},\qquad F_1(z)=\frac1{1-hz-pz^2}.$$
Each coefficient of exact cost $N$ is $\asymp_p\Lambda_p^N$, and the same is true of the cumulative count. This proves the upper bound. Conversely take a fixed $i$, begin the high word with digit zero, and choose any remaining word with cost at most $L-a_0-|c+2b|-3$. These words all give distinct $m$, exact $p$-valuation $a$ at that offset, and a failed $p$-test. They provide the lower bound for the local forward failure. Monotonicity between neighboring powers of $p$ extends the two-sided order to arbitrary $X$.

For the **difference** of local events at $k=2$, if $p=3$ a large valuation can contribute only at $i=2$. Here $v_3(4(2m+1)(2m+3))=1$, the low block has $c=1$, and the tests disagree exactly when $C(t;1)=a$, that is, when total cost is $L$. The first high digit is 0 or 1; these nonempty words have generating function $zF_0+z^2F_1$. Its cost-$L$ coefficient grows as $\Lambda_3^L$. Words with $a<a_0$, including $a<0$, have bounded carry count and contribute $O_k(L^{O_k(1)}2^L)$. At $p=2$ the multiplier always has valuation two, and $c=0$ at $i=1$, $c=1$ at $i=2$. The two admissible costs are $L+c-2,L+c-1$, and the first high digit is zero. Its generating function is $z/(1-z-z^2)$. Removing the bounded-carry words costs only a polynomial in $L$. This gives the claimed local lower exponents. Passing every other prime is required for membership in the global difference.

The verifier enumerates small dyadic and ternary ranges, compares recurrence valuations with independent Kummer carries at both endpoints, and checks the legal word costs. To replay the Lean source, compile the linked dependency as the module named DilatedWindow, add its object directory to LEAN_PATH, and run lake env lean on FactorialTransfer.lean in the pinned event checkout. [Finite independent enumeration](local_counts.py)
