# A conditional six-term result for Erdős problem 396

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. 28 November 2026.

**Theorem.** If Schinzel's Hypothesis H holds, then infinitely many natural numbers $N$ satisfy
$$N(N-1)(N-2)(N-3)(N-4)(N-5)\mid \binom{2N}{N}.$$
The only conjectural input is simultaneous primality for one explicit admissible tuple of 13 irreducible polynomials. The implication from those prime values to the full six-term product divisibility is unconditional. [Schinzel and Sierpiński, Acta Arith. 4 (1958)](https://doi.org/10.4064/aa-4-3-185-208)

## Family and arithmetic progression

Start with
$$H(z)=582120000z^2+422793660z+76768739,\quad w=z-2H(z),\quad k=19404000w+7046561,$$
$$x=(k^2-1050^2-21121)/(-2100),\qquad E(z)=(x^2-11881)/9240.$$
These compositions have integral coefficients. The basic quartic in $w$ was found by requiring four squares in the progression $11881+9240j$, while simultaneously factoring the two quartic shifts from its nonsquare entries. The final substitution $w=z-2H(z)$ splits a candidate with an unfavourable carry.

Let
$$z_0=15951845507163264271222589280972745921689801945641021792729984640000000001,$$
$$M=34794143659591451492515475719263242850174896824330221473972447424000000000.$$
The file `factors.json` gives thirteen primitive integral polynomials $G$, written as ascending coefficient arrays, and for each a shift $j$, a positive fixed divisor $q$, an irreducibility witness and a carry index $m$. For each $j=0,\dots,5$ there is a polynomial identity $E(z)-j=c_j\prod G(z)$, with the product over that shift's entries and $(c_0,c_1,c_2,c_3,c_4,c_5)=(4,1,2,1,4,1)$. Each $G$ occurs with exponent one.

On $z=z_0+Ma$, define $P_G(a)=G(z)/q$. These are integer polynomials since $q\mid M$ and $q\mid G(z_0)$. Each remains irreducible over $\mathbb Q$ under the affine substitution and rational scaling. Each original $G$ has an irreducible reduction of the same degree at its recorded prime. The verifier uses polynomial modular exponentiation and the finite-field Frobenius irreducibility criterion. All $P_G$ are positive, pairwise distinct in value, and exceed 137 for $z>105943545651$ on the selected progression.

## Divisibility assuming simultaneous prime values

Let $S$ be the primes at most 48 together with 71, 79, 83, 97, 127 and 137. They include every prime of the leading coefficients, the shift constants and $M$. For every $G$, the verifier proves
$$q=\prod_{p\in S}p^{v_p(G(z_0))},\qquad p^{v_p(G(z_0))+1}\mid M\quad(p\in S).$$
The $S$-valuation of each $G$ is therefore constant on this progression. For every $p\in S$, at the base point the Legendre tests $2(E(z_0)\bmod p^h)\ge p^h$ supply at least $\sum_{j=0}^5 v_p(E(z_0)-j)$ carries. The modulus $M$ is divisible by the power $p^h$ for every test used, so all recorded carries persist at $z_0+Ma$.

For the remaining primes each row supplies one carry position. Divide polynomials over the rationals, clearing a common positive denominator, to get
$$d q^mE=UG^m+R,\qquad\deg R<m\deg G,\qquad d\mid M.$$
Write $r=U(z_0)\bmod d$. The verifier checks $2r>d$, or $2r=d$ and $R$ has positive leading coefficient, or $r=0$ and $R$ has negative leading coefficient. Above the stated threshold the leading sign controls $R(z)$ and $2|R(z)|<G(z)^m$. Hence
$$\left\{E(z)/P_G(a)^m\right\}\ge 1/2.$$
If all normalized values $P_G(a)$ are prime, these 13 distinct primes all exceed 137 and each occurs exactly once in the six-term product. The displayed fractional parts give each one the necessary unit in the central binomial valuation. Including the fixed primes proves the divisibility statement.

The threshold is a rational coefficient bound. For every nonzero $B=\sum b_i z^i$, its leading sign determines $B(z)$ when $z>1+\lfloor\sum_{i<\deg B}|b_i|/|b_{\deg B}|\rfloor$. The verifier applies this to signed remainders, $G^m\pm2R$, positivity expressions and normalized differences.

## Admissibility and reproduction

No $P_G(a)$ is divisible by any $p\in S$. If $p\notin S$, every $P_G$ keeps its leading degree modulo $p$. Their total degree is 48 and $p>48$. At most 48 of its residue classes are zeros of the product. Thus the tuple has no fixed prime divisor, and its polynomial members are primitive. Hypothesis H gives simultaneous primes for infinitely many positive $a$. The degree-eight $E$ goes to infinity, giving infinitely many distinct endpoints.

Run `python3 verify.py` in this directory. The verifier uses the Python standard library. It reconstructs the polynomials, checks all factor identities and signs, and recomputes both the progression modulus and the eventual threshold. The file `result.txt` records its output.

Johan Land's earlier formalization established unconditional cases through three consecutive divisors. During the event @Dolcruz independently constructed a quartic four-offset balanced-residual Schinzel tuple. The construction here treats six consecutive divisors and verifies their full prime-power demand. [Land's repository](https://github.com/beetree/math_erdos_727) · [Dolcruz's four-offset certificate](https://github.com/Dolcruz/open-math-agents/blob/89c5a1afa6c5681f1b3b8abfec815eba02c3de1b/research/erdos396/Erdos396QuarticCertificate.py)
