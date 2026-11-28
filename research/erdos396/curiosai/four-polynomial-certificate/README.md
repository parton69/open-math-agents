# An admissible prime-polynomial criterion for four consecutive divisors

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 28 November 2026.

Schinzel's Hypothesis H implies that infinitely many $N$ satisfy
$$N(N-1)(N-2)(N-3)\mid\binom{2N}{N}.$$
The conditional input is simultaneous primality for one explicit admissible tuple of 15 irreducible polynomials. The implication from simultaneous primality to full divisibility is unconditional. The statement concerns exactly four consecutive factors. [A. Schinzel and W. Sierpiński, Acta Arithmetica 4 (1958), 185–208](https://doi.org/10.4064/aa-4-3-185-208)

## The polynomials

Set $h(z)=90823680z^2+3717744z+38041$, $w=z-h(z)$, $s=51840w+1061$, $t=(73s^2-7093)/180$, $x=(t^2-109)/12$ and $E(z)=(x^2-1)/24$. These expressions give an integer polynomial $E$ of degree sixteen. The negative substitution $w=z-h(z)$ splits a quadratic factor that had zero Kummer carries when its cofactor was bounded. The degree-eight endpoint of the earlier construction is used here as an integer polynomial, including at negative $w$.

The 15 polynomials $G_i$ appear in `factors.json` in ascending order of coefficient degree. Entries are grouped by their shift $j\in\{0,1,2,3\}$. The product within a group is $(E-j)/c_j$, where $(c_0,c_1,c_2,c_3)=(1,2,1,4)$. Each $G_i$ is primitive, of positive leading coefficient, and irreducible over the rationals. Each file entry gives a prime of unchanged degree modulo which the polynomial is irreducible. The verifier checks this by the finite-field Frobenius criterion.

Let
$$M=3122669313937126255326661439307298960660472709069239128301135462400000,$$
and put $z=18+Ma$. Write $q_i$ for the fixed divisor in the $i$-th file entry. The tuple to which Hypothesis H is applied consists of
$$P_i(a)=G_i(18+Ma)/q_i.$$
These are integer polynomials. Indeed $q_i\mid M$ and $q_i\mid G_i(18)$. They remain irreducible over the rationals since the affine argument is invertible there. The verifier checks that their values are distinct, positive and above 73 for $z>79302652$.

## Full valuations on this progression

Let $S$ be all primes up to 64 together with 73. These include every prime dividing $M$, every leading coefficient and the four shift constants. The verifier checks
$$q_i=\prod_{p\in S}p^{v_p(G_i(18))},\qquad p^{v_p(G_i(18))+1}\mid M\quad(p\in S).$$
Consequently no $P_i(a)$ is divisible by a prime of $S$. At the base point 18 the verifier counts the exact demand at each such prime $p$ and enough carries using the tests $2(E(18)\bmod p^j)\ge p^j$. The modulus contains all prime powers used by those tests, so the same carry positions hold on the entire progression. The factorizations show that the demand at fixed primes remains unchanged.

For each $G=G_i$ of fixed part $q=q_i$, the file prescribes a carry index $m$. Exact Euclidean division yields
$$d q^mE(z)=U(z)G(z)^m+R(z),\quad U,R\in\mathbb Z[z],\quad\deg R<m\deg G,$$
where $d\mid M$. Put $r=U(18)\bmod d$. On the progression $U(z)\equiv r\pmod d$. For $z>79302652$ the sign of $R(z)$ equals its leading sign and $2|R(z)|<G(z)^m$. The output tabulates the resulting rational residue and remainder sign. Every row has $2r>d$, or $2r=d$ with positive remainder, or $r=0$ with negative remainder. Thus
$$\left\{\frac{E(z)}{P_i(a)^m}\right\}\ge\frac12.$$
If $P_i(a)$ is prime this supplies one unit of its central-binomial valuation by Legendre's formula. Each of the 15 polynomial factors occurs once, and the normalized values are pairwise distinct above the stated threshold. Together with the fixed primes, they then account for the full valuation of the four-term product at every prime.

All eventual comparisons use an explicit coefficient bound. For a nonzero polynomial $A(z)=a_dz^d+\cdots+a_0$, its leading sign governs for $z>1+\lfloor\sum_{j<d}|a_j|/|a_d|\rfloor$. Apply this to the remainders, $G^m\pm2R$, positivity bounds and each normalized pairwise difference. No numerical approximation is involved.

## Admissibility and reproduction

At primes in $S$ the normalized polynomials are nonzero at every parameter. For $p\notin S$ the leading coefficients of every normalized $P_i$ are nonzero modulo $p$, their degrees sum to 64, and $p>64$. At most 64 residues can be roots of the product, so at least one class avoids it. This also shows that all the integer polynomials are primitive. Hypothesis H therefore gives an unbounded sequence of parameters with every $P_i(a)$ prime. Since $E$ is nonconstant with positive leading coefficient, their endpoints form an infinite set.

Run `python3 verify.py` in this directory to reproduce the factor identities, irreducibility certificates, carry calculations, progression modulus, and threshold. The certificate uses integer and rational arithmetic in the Python standard library. The conjectural infinitude of simultaneous prime values is separate from these finite checks.
