# Independent mathematical audit: the variable-c dyadic family

**Date:** 1 December 2026  
**Scope:** independent mathematical review and exact integer checks. No new Lean compilation or remote mutation was performed for this audit.

## Verdict

No counterexample was found under the stated assumptions. The arithmetic H1 is correct, its natural-number formulation avoids subtraction problems, and the proposed main implication has the exact quantifiers and target required by the current catalogue parent. The simultaneous-prime statement H2 remains open. Irreducibility and local admissibility do not supply the required prime values in its moving finite window.

The distinctions from Pajunen's sufficient Theorem 2 and from the Koa Okano sibling are valid distinctions between configurations. They are not a proof of novelty, priority, or logical independence of the corresponding infinitude hypotheses.

Two algebraic strengthenings were independently checked during the review:

1. The quartic Q_x is irreducible over Q for every integer x >= 0, not just for even x.
2. The pair P_x,Q_x is locally admissible for every fixed integer x, not just for powers of two. It also satisfies an integer polynomial Bezout identity.

An additional complementary family sent by the coordinating researcher is reviewed in Appendix A. Its arithmetic and local conditions also pass. That appendix does not alter the prepared above-family reduction.

## 1. Reviewed snapshots and provenance

The canonical note, reduction, and arithmetic interface were frozen in agreement with the author. All three hashes below were rechecked immediately before writing this audit.

| Source | SHA-256 |
|---|---|
| research-note.md | 424db852799ab923698d647b8bc661d48439f8aa696ae39885862cefecf1a548 |
| Erdos470.erdos_470.parts.ii.R3.H2.R2.lean | 3f4e829a6737fb185cc47d630299b4a190e0d74de000d622f53d8196a166b4d9 |
| VariableCArithmetic.lean | e27f69629db8c340dc1d749e9cac0eb0e6899112817919f308fcb5e06200118c |
| scan_variable_c.py | 937f9cef1141a121a2c779cc9fa0364e66d3b625b4e92dc6b3db9a9b9f8f4092 |
| scan_variable_c.json | 6bdd2bd07571be71ca6f89d3a117ac02985433ee994d53414c396063d0295eba |
| scan_variable_c_counts.csv | 8edd59e552b1c61d74e6e59e438bca2fe53c90445ba43cf680510f3cedab42d9 |
| lucas_m24_c157.json | 297fe22a01cbf260ddbcaeea51e8c76923e49af0e1cad29b18d1bee541396958 |
| verify_lucas.py | 8afecb274fbb1b3ba7eafe86896a7d885199fc1eb89a1859d2d6d5f72dc8e082 |
| VariableCPrimes.lean | 91c68b25ebaf420c3d3778097b077da011a4870da4f8e64c2332942d8e26721d |

VariableCPolynomials.lean was actively being edited when the mathematical review began and was initially excluded from the frozen source audit. Its final source and successful build evidence were subsequently inspected; see section 9. The broader odd-x quartic irreducibility argument below remains a paper proof.

Archived inputs under research/weird470-refinements/lean:

| Source / reviewed role | SHA-256 |
|---|---|
| DyadicGeneral.lean: construction and theorem admissible | a2860d23ed7bbabacfdd0b19363d718e460e11b1d83e491fb3238654a62cfb5e |
| Construction.lean: positive_parameter_family and primitive-weird interface | 4e39c4436c30a14d472c06595a17f3786aebbe4efd0f8a1fe5e150f8da689e18 |
| IannucciBound.lean: definition of BlockFree | 3486c7faf057dae81474cef322f755189546469cc1b192d43dd6fb94664931f4 |

The arithmetic family is already present in the archived DyadicGeneral theorem. The new natural-number interface and proposed catalogue reduction should therefore be described as integration of that construction, without implying that this audit establishes a new priority date for the family.

The catalogue files were independently retrieved at upstream commit **a27ef5e6441ba1ba0f1009f76a654061860f8c61**:

| Source | SHA-256 | Git blob SHA-1 |
|---|---|---|
| reductions/Erdos470.erdos_470.parts.ii.R3.lean | faa0d8b509f590f294ee97e077774e4f1901097e0ac57b05ff6249eb8648a629 | 7355ce93324881a961ba6673899b8d2d6bcb512d |
| reductions/Erdos470.erdos_470.parts.ii.R3.H2.R1.lean | 348fa6225ca385dc3159e987c46b809d36d55da9f1d7c54141eacc1d2756607a | ac6309f1686870ea5881462143a3b897e5d37d41 |

Primary external sources independently opened:

- [Pajunen, On Primitive Weird Numbers, pp. 162–166](https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf), especially Theorem 2 on printed p. 163.
- [Iannucci, On Primitive Weird Numbers of the Form 2^k pq, arXiv:1504.02761](https://arxiv.org/pdf/1504.02761), especially sections 2–4.
- [Pinned catalogue parent](https://github.com/lefttosolve2/open-math-agents/blob/a27ef5e6441ba1ba0f1009f76a654061860f8c61/reductions/Erdos470.erdos_470.parts.ii.R3.lean).
- [Pinned Koa Okano sibling](https://github.com/lefttosolve2/open-math-agents/blob/a27ef5e6441ba1ba0f1009f76a654061860f8c61/reductions/Erdos470.erdos_470.parts.ii.R3.H2.R1.lean).

No PDF-byte digest is claimed: these two articles were inspected through the retrieved primary PDF representations.

## 2. Arithmetic H1: a full independent derivation

Assume integers c >= 3 and x >= c^3-c+3. Define

\[
\begin{aligned}
M&=x^3-1,&t&=x+c,&r&=x+c-c^3-2,\\
d&=x^2-(c+1)x+c^3+c^2-c+1,\\
P&=M+d,&Q&=t(P+1)+1,&E&=M(P+1)-dQ.
\end{aligned}
\]

The hypotheses imply x >= 27 and 1 <= r < t. Direct expansion gives

\[
M=t(d+r)+r+1
\]

and, with e=d-(t+1)r-1,

\[
e=(c^3-3c)x+c^4+2c^3+2>0.
\]

Here c^3-3c is positive for c >= 3, and x is positive. Consequently

\[
d=e+(t+1)r+1\ge2,\qquad
M-d=(t-1)d+tr+r+1>0.
\]

Thus 2 <= d < M. In particular P > M+1=x^3, and Q>P>0.

Set A=r(t+1)+1. Expanding the preceding identities yields

\[
E+e=AP,\qquad
E-rQ=(r+1)P-d+1>0.
\]

The last expression is positive because P=M+d and M,d,r are positive. Also

\[
(r+1)Q-E=(t-r-1)P+(r+1)(t+1)+e>0.
\]

The coefficient t-r-1 is nonnegative, and the other terms are positive. Hence

\[
rQ<E<(r+1)Q,\qquad E>Q
\]

because r >= 1. The requested conclusion Q <= E is therefore slightly weaker than what follows.

Suppose, for a contradiction, that

\[
E=\alpha+\beta P+\gamma Q,\qquad
0\le\alpha\le M,\quad \beta,\gamma\ge0
\]

with all coefficients integral. Since Q>0 and E<(r+1)Q, necessarily gamma <= r. Because Q is congruent to t+1 modulo P and E+e is divisible by P,

\[
P\mid \alpha+e+\gamma(t+1).
\]

But

\[
0<\alpha+e+\gamma(t+1)
 \le M+e+r(t+1)=M+d-1=P-1,
\]

which is impossible. This argument does not need upper bounds on beta or gamma. In particular, it proves the bounded BlockFree statement used by the archived construction.

### Natural-number translation

The additive specification

\[
p+(c+1)x+c=x^3+x^2+c^3+c^2
\]

is exactly p=P. The window c^3+3 <= x+c is exactly x >= c^3-c+3 when interpreted in the integers; it does not introduce a truncated subtraction.

Write B=x^3 and S=(B-1)(p+1)(q+1). The integer identity

\[
S-Bpq=(B-1)(p+1)-(p-(B-1))q=E
\]

and E>q>0 imply Bpq<S. Therefore the natural subtraction S-Bpq agrees with the integer excess.

If a parent block contained E,

\[
ap+bq\le E<ap+bq+B,
\]

then alpha=E-ap-bq would be a nonnegative integer strictly smaller than B, hence alpha<=M. Taking beta=a and gamma=b contradicts the preceding argument. This is precisely H1's block exclusion. No primality or power-of-two assumption is used in this arithmetic step.

The archived BlockFree definition bounds all three coefficients between 0 and M. The proposed Lean interface correctly obtains those bounds from a,b<B and the block remainder <B. The stronger unbounded-coefficient statement above is a paper consequence, not an assertion about the exact type already compiled in the archive.

## 3. Quantifiers, finite window, and mapping to the parent

The proposed prime hypothesis is

\[
\forall J\in\mathbb N,\ \exists m\ge\max(J,5),\ 
\exists c\ge3:\quad c^3-c+3\le2^m,
\quad P_{2^m}(c),Q_{2^m}(c)\text{ prime}.
\]

The auxiliary natural numbers p and q in the Lean formulation are uniquely specified by the two displayed equations. They do not weaken the prime-value requirement.

Given the parent's requested lower bound K, take a witness from H2 with J=K and set

\[
k=3m-1.
\]

Because m>=5, natural subtraction is exact, k>=m>=K, and

\[
2^{k+1}=2^{3m}=(2^m)^3=B.
\]

H1 supplies B<p<q, positive abundance and the exact excluded blocks. Primality comes from H2; p<q supplies p≠q. These are all the fields of the current parent R3.H2, with no change of quantifiers or additional implicit hypothesis. Dropping the extra E>=q conjunct in main is legitimate because the parent does not require it.

The window is finite for each fixed m. Its upper endpoint is the largest integer C_m with C_m^3-C_m+3<=2^m; the defining function is strictly increasing for c>=1. Its size is of order 2^(m/3). The explicit requirement m>=5 is consistent with the first nonempty dyadic window: c>=3 forces x>=27.

For even x, P is congruent to c modulo 2. Within the window P>x^3>2. Thus even c cannot produce prime P, and the scan's restriction to odd c is exhaustive for the actual dyadic prime-pair search.

This establishes the conditional implication H1 ∧ H2 -> parent H2. It neither proves H2 nor closes the Erdős problem.

## 4. Irreducibility and the Bezout identity

### Cubic

As a polynomial in c,

\[
P_x(c)=c^3+c^2-(x+1)c+x^3+x^2-x.
\]

The substitution c=u-x-1 gives

\[
F_x(u)=u^3-(3x+2)u^2+3x(x+1)u+1.
\]

For integer x>0 this monic cubic could have a rational root only at u=±1. Yet

\[
F_x(1)=3x^2>0,\qquad
F_x(-1)=-3x^2-6x-2<0.
\]

It has no rational root and is irreducible over Q.

### Quartic, including all positive odd x

For even x, the reduction modulo 2 is the irreducible polynomial

\[
c^4+c^3+c^2+c+1.
\]

It has no root in F_2 and is not divisible by the only irreducible monic quadratic c^2+c+1, whose remainder is c+1.

A separate argument removes the parity restriction. Under the same translation,

\[
G_x(u)=u^4-3(x+1)u^3+(3(x+1)^2-1)u^2
 +(2-3x^2-3x)u-1.
\]

It has no rational root for x>=0: a root would be ±1, whereas

\[
G_x(1)=1,\qquad G_x(-1)=6(x+1)^2-3>0.
\]

If G_x factored into two monic quadratics over Q, Gauss's lemma would give integer quadratic factors. Their constant terms must be epsilon and -epsilon, with epsilon=±1. Write their linear coefficients a,b. Comparing the cubic and quadratic coefficients gives

\[
a+b=-3(x+1),\qquad ab=3(x+1)^2-1.
\]

Therefore

\[
(a-b)^2=4-3(x+1)^2<0\qquad(x\ge1),
\]

a contradiction. The remaining case x=0 is covered by the modulo-2 proof. Thus Q_x is irreducible over Q for every integer x>=0. In particular both polynomial irreducibility conclusions hold for every x=2^m, even m=0, although m=0 is irrelevant to the nonempty construction window.

The stated domains matter. An unrestricted assertion for every integer x would be false: P_0(c)=c(c^2+c-1), and Q_{-1}(c)=(c^2+c-1)(c^2-c+1).

### Coprimality stronger than distinct irreducibility

Put Z=x^2-xc+c^2-1 and t=x+c. Direct multiplication gives

\[
P=(t+1)Z+1,\qquad Q=tP+t+1,
\]

hence

\[
(1+tZ)P-ZQ=1.
\]

This identity holds over Z[x,c]. It proves gcd(P(x,c),Q(x,c))=1 at every integer pair and comaximality of the polynomial pair. In particular they have no common zero modulo any prime. Their resultant with respect to c is -1; this was also checked by exact symbolic computation. None of these facts alone asserts that either value is prime.

## 5. Local admissibility: a general statement

For every fixed integer x, the product P_x(c)Q_x(c) has no fixed prime divisor as c ranges over the integers.

For a prime ell>=11, it is a monic polynomial of degree 7 modulo ell, so it has at most seven roots and cannot vanish on every residue. For the remaining primes, the following complete residue certificates apply to arbitrary x, not just dyadic x.

| ell | x residues in order | chosen c residues | resulting (P,Q) residues in order |
|---|---|---|---|
| 2 | 0,1 | 1,1 | (1,1),(1,1) |
| 3 | 0,1,2 | 2,1,0 | (1,2),(1,2),(1,2) |
| 5 | 0,1,2,3,4 | 3,3,3,3,3 | (3,3),(1,4),(2,1),(2,4),(2,2) |
| 7 | 0,1,2,3,4,5,6 | 1,0,0,0,0,0,0 | (1,3),(1,3),(3,2),(5,5),(6,1),(5,3),(1,6) |

Every displayed component is nonzero. The ell=3 choice has x+c≡2, so the Bezout factorization immediately gives P≡1 and Q≡2. The other finite rows are direct polynomial evaluations and were independently recomputed.

The note's dyadic CRT choices c≡63 mod210 for odd m and c≡133 mod210 for even m are correct. These representatives do not belong to every small construction window, a limitation the note already states. For example, m>=22 is a sufficient uniform bound for both numerical representatives to fit; no claim about the existence of a prime pair follows from fitting them.

## 6. The uniformity gap in Schinzel H

For each fixed positive x, the original above-family polynomials have positive leading coefficients, are irreducible, and satisfy the local condition. A fixed-polynomial version of Schinzel H would therefore concern prime pairs at arbitrarily large c for that fixed x.

That is a statement of the shape

\[
\forall m,\ \forall C,\ \exists c\ge C:
 P_{2^m}(c),Q_{2^m}(c)\text{ prime}.
\]

The required construction statement instead places an upper bound c<=C_m on a finite interval that moves with m. Applying Schinzel H separately at each fixed m gives no bound on a first prime-producing c relative to C_m. No rearrangement of these quantifiers supplies H2.

This is a limitation of that proposed deduction, not a proof of formal logical independence from every possible consequence of Schinzel H. A suitable additional uniform prime-value theorem could be sufficient, but none is proved or supplied here.

The heuristic candidate count of order x^(1/3)/(12(log x)^2) must remain explicitly heuristic, with varying local factors. Likewise, the summable fixed-c model in m does not prove that any fixed c produces only finitely many prime pairs.

## 7. Comparison with prior constructions

### Pajunen's sufficient Theorem 2

Use B=2^(alpha+1) and write Pajunen's p=B+u. Its lower bound q>=(Bp-i)/(u+2), together with 1<=i<=u, implies

\[
E-q=(B-1)(p+1)-(u+2)q
 \le B-1-p+i=i-u-1<0.
\]

The present family satisfies E>Q, so the same prime pair and exponent cannot belong to that sufficient family. This comparison uses only the cited lower bound; it does not exclude Pajunen's broader necessary-and-sufficient Theorem 1 or all historical parametrizations. Iannucci's divisor-block formulation remains shared background.

### Koa Okano's current sibling

The inspected sibling sets p=2B-a, q=2B+b with a=b+4+2u<B. Hence b<B and q<3B. Here x>=27, P>B=x^3, and

\[
Q=(x+c)(P+1)+1>3B.
\]

Thus the parameter configurations are disjoint. Since odd prime factors and the 2-adic valuation determine the representation 2^k p q up to exchanging p,q, this also prevents the same resulting primitive weird integer from occurring in both constructions. It does not show that either open existence hypothesis logically implies or excludes the other.

No exhaustive priority search or novelty certificate is furnished by this audit.

## 8. Exact computational checks and their limits

The reviewer independently expanded nine identities, including both shifts, the natural excess identity and the Bezout identity. All gave zero; the resultant was -1. Exact integer checks on 2,574 choices near the admissibility boundary, with 3<=c<=200, confirmed the stated inequalities. These finite checks support transcription checking; the proof in section 2 supplies the general argument.

All 641 stored scan rows were checked for their window, parity, uniqueness, exact p,q,E,n formulas and agreement with per-scale counts. Each reported upper endpoint was checked against both neighboring inequalities. The totals 2,541,331 odd candidates and 35 hit scales are internally correct. This did not rerun every probable-prime test or independently prove all 641 pairs prime.

The recursive Lucas certificate for m=24,c=157 was independently checked with exact integers:

- all 28 nodes were reached;
- 16 terminal nodes passed deterministic trial division;
- 12 internal nodes supplied a complete prime factorization of n-1 and an element a with a^(n-1)=1 mod n and a^((n-1)/ell) != 1 mod n for every prime ell dividing n-1.

These conditions force the order of a modulo n to be n-1, which cannot occur for a composite n because phi(n)<n-1. Thus this is a full primality argument, not a probable-prime screen.

The verified roots and family values are

\[
\begin{aligned}
p&=4722366764341975018609,\\
q&=79228908648168414443901911531,\\
E&=1022645456294093390771256056134800616,\\
n&=883431904716378124302675129983825423632672625727386553444533114232635392.
\end{aligned}
\]

The mathematical construction and those primality certificates certify the stated example. This audit does not replace a Lean kernel check of VariableCPrimes.lean or the exact catalogue candidate, and makes no discovery or size-record claim.

## 9. Subsequently inspected kernel-validation evidence

After completing the independent derivations, the reviewer inspected the author's validation-report.md, validation-summary.json, and the complete AuditVariableC.build.log. The four recorded final runs all have exit code 0. For every run, the current canonical source and its isolated build copy were independently compared byte for byte with the recorded SHA-256. All matched. This is inspection of the author's successful kernel-check evidence, not a second compilation by this reviewer.

| Final source or evidence file | SHA-256 |
|---|---|
| VariableCArithmetic.lean | e27f69629db8c340dc1d749e9cac0eb0e6899112817919f308fcb5e06200118c |
| VariableCPrimes.lean | 91c68b25ebaf420c3d3778097b077da011a4870da4f8e64c2332942d8e26721d |
| VariableCPolynomials.lean | 07f23f4d71bd888d40aa55a653c4fe61aac0fc571f5b8d58a81ad1d79802d3ec |
| AuditVariableC.lean | e97c00a5ca64613fbdcbb2e0154499b6da65a41e5b3742e348c1bf22cc07d6c1 |
| validation-report.md | 4f11b11563cb67b1a6df5039815b037b547d57e105ad8342723b593682c3491a |
| validation-summary.json | 57e9b025bbfd6dbb54e6d09ae1f9d80df54a2b5b060daeddbf5e3e4279d5a46e |
| AuditVariableC.build.log | cb77de7e0da82f4fa96709122f050940c6eaf435ee7d2c0464a1735933501b1e |

The recorded environment is Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with single-threaded compilation, the memory flag -M4500, and both implicit-variable options disabled.

The exposed declarations agree with the intended mathematical statements. The successful sources establish the natural-number arithmetic H1, the two explicit primes and primitive-weird example, integer-value and polynomial coprimality, cubic irreducibility over the integer polynomial ring for x>0, quartic irreducibility there for even x, and absence of a fixed prime divisor for every integer x. The last theorem explicitly quantifies over every natural prime ell and returns an integer c with ell not dividing the product.

All ten audited central declarations use only propext, Classical.choice and Quot.sound; the union in the inspected log is exactly that set. The integer-polynomial irreducibility statements imply rational irreducibility by the usual Gauss-lemma argument; no separately compiled rational-polynomial corollary is asserted here. Quartic irreducibility for positive odd x remains the independent paper extension of section 4.

The exact catalogue reduction wrapper and the official platform check are still marked pending in this inspected validation snapshot. A successful H1 module is not a substitute for checking that wrapper against the current parent. The historical failed development attempts remain documented by the author; they are not represented as final successes.

## Appendix A. Independent review of the complementary t=x-c family

This appendix reviews formulas sent by the coordinating researcher during the audit, rather than a frozen new source file. They must be separately tied to the eventual below_cube source hash and Lean verdict. The prepared above-family reduction was not modified.

Assume integers c>=2 and x>=c^3+c-1. Define

\[
M=x^3-1,\quad t=x-c,\quad r=c^3-2,\quad
d=x^2+xc+c^2-c^3+2.
\]

Then x>=9, r>=6, t>=r+1, and direct expansion gives

\[
M=t(d+r)+r+1.
\]

The remainder is

\[
\begin{aligned}
e&=d-(t+1)r-1\\
 &=x(x-c^3-c+1)+(2c+1)x+c^2(c-1)^2-2c+3>0.
\end{aligned}
\]

The first summand is nonnegative. The second is positive. The final part is positive because c>=2 implies c^2(c-1)^2>=c^2 and c^2-2c+3=(c-1)^2+2>0. Thus the same residue proof from section 2 applies to

\[
P=x^3+x^2+xc+c^2-c^3+1,\qquad
Q=(x-c)(P+1)+1.
\]

In particular it gives P>x^3, Q>P, E>=Q and BlockFree. For x=2^m, the first possible scale is m>=4; taking k=3m-1 yields primitive weird numbers whenever both factors are prime.

Put Z=x^2+xc+c^2. The identities

\[
P=(x-c+1)Z+1,\qquad
(1+(x-c)Z)P-ZQ=1
\]

are correct. With u=x-c+1 the cubic and quartic become

\[
\begin{aligned}
F_x(u)&=u^3-(3x+2)u^2+(3x^2+3x+1)u+1,\\
G_x(u)&=u^4-3(x+1)u^3+3(x+1)^2u^2
 +(1-3x^2-3x)u-1.
\end{aligned}
\]

For x>=0,

\[
F_x(1)=3x^2+1,\quad F_x(-1)=-3(x+1)^2,\quad
G_x(1)=1,\quad G_x(-1)=6(x+1)^2-1
\]

are nonzero. No linear factor exists. Hypothetical monic quadratic factors of G_x have constants ±1, and their linear coefficients satisfy

\[
a+b=-3(x+1),\quad ab=3(x+1)^2,\quad
(a-b)^2=-3(x+1)^2<0.
\]

Both factors are therefore irreducible over Q for x>=0. The sign of the leading coefficient of P as a polynomial in c is -1; the affine change of variable preserves irreducibility.

There is no fixed-prime obstruction, even for arbitrary fixed integer x:

| ell | witness choice | nonzero values |
|---|---|---|
| 2 | c=0 | (P,Q)=(1,1) for both x residues |
| 3 | c≡x | (1,1) |
| 5 | c≡x | (3x^2+1,1); the first entry never vanishes mod5 |
| 7 | c=0 except x≡4, where c=2 | for x=0,…,6: (1,1),(3,5),(6,1),(2,3),(1,5),(4,5),(1,6) |

For primes ell>=11 the product has degree 7 and leading coefficient -1, so the same root bound applies. For even x, P and Q are odd for every c; restricting this complementary scan to odd c would therefore omit valid candidates.

**Additional Schinzel caveat:** with x fixed, the complementary P_x(c) tends to minus infinity as c tends to plus infinity. The usual positive-leading-coefficient formulation of Schinzel H cannot be applied directly to that positive-c direction. Replacing c by -v, or using the monic u-polynomials, concerns c tending to minus infinity, outside the construction window. This does not invalidate the finite-window prime hypothesis; it reinforces the need for a separate uniform statement.

Finally the two admissible families are disjoint even before comparison with Pajunen or Koa. Both windows imply x>c^2. For the original family,

\[
P-(x^3+x^2)=(c+1)(c^2-x)-c<0,
\]

whereas for the complementary family,

\[
P-(x^3+x^2)=c(x-c^2)+c^2+1>0.
\]

At a fixed dyadic scale their smaller prime factors lie on opposite sides of x^3+x^2. Across scales, the 2-adic valuation 3m-1 fixes m. Thus no prime-certified resulting integer can belong to both families.

The complementary identities and inequalities were independently expanded and checked at 995 boundary choices; all small-prime residue classes were checked exhaustively. These checks and the derivation establish the paper argument only, pending the separate source and kernel validation.

