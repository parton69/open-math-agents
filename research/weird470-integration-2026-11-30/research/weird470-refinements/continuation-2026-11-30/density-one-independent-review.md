# Density one for the high-abundance cubic bound

## Independent mathematical review and complete derivation

Date: 2026-11-30.

**Review conclusion.** The proposed density-one argument is mathematically
sound. It combines an already verified necessary near-cube obstruction, a
bounded family of cubic equations, the published polynomial S-part theorem of
Bugeaud–Evertse–Győry, and an elementary counting argument. The conventional
mathematical conclusion is unconditional: the external input is a proved
theorem, not a conjecture. The complete conclusion is **not yet a fully
formalized Lean theorem**. The current Lean development proves the elementary
reduction and the density implication with the precise Diophantine finiteness
statement supplied as an explicit theorem parameter. It does not declare that
parameter as a new axiom or prove it.

The argument in fact gives a uniform result over translated long intervals:
the exceptional exponents have upper Banach density zero. Ordinary natural
density zero follows immediately.

## 1. Statement and quantifiers

For an exponent \(k\ge1\), put \(M_k=2^{k+1}-1\). Let \(U(k)\) be the
following assertion:

> For every pair of distinct odd primes \(p<q\), if
> \(n=2^kpq\) is weird and its abundance
> \(E=\sigma(n)-2n\) satisfies \(E\ge q\), then
> \(E^3<M_k^5\).

Set \(U(0)\) to be true, as in the Lean definition, where the conclusion is
guarded by \(k\ge1\). Define the exceptional set
\[
 B=\{k\in\mathbb N:\neg U(k)\}.
\]

**Theorem.** The set \(B\) has upper Banach density zero. In particular,
\[
 \lim_{L\to\infty}\frac{\#\{0\le k<L:U(k)\}}{L}=1.
\]
Equivalently, for every \(\varepsilon>0\), there is an \(H_0\) such that
every interval of \(H\ge H_0\) consecutive nonnegative exponents contains
at most \(\varepsilon H\) exceptions.

The statement counts **exponents with a uniform property**, not weird
integers or prime pairs. It permits \(U(k)\) to hold when there are no
qualifying prime pairs. It neither asserts that only finitely many exceptions
exist nor establishes the existence of infinitely many primitive weird
numbers. The hypothesis \(E\ge q\) is retained throughout.

## 2. Previously verified near-cube obstruction

Call an integer \(M\) obstructed when there exists an integer \(t\) such that
\[
 2\le t<M,\qquad t\mid M,\qquad
 t^3+t^2+t\le M,\qquad M^2<[t(t+1)]^3. \tag{1}
\]
Write \(\mathcal O(M)\) for this property.

The earlier formal development proves
\[
 \neg U(k)\ \Longrightarrow\ \mathcal O(M_k). \tag{2}
\]
This is the contrapositive of
`NearCubeSuccessor.unit_of_no_near_cube`. Its underlying arithmetic theorem is
`PrimeCore.supercritical_has_near_cube_divisor`: a high-abundance weird tuple
with \(E^3\ge M^5\) supplies exactly the witness in (1). The previously
proved conversion from weirdness supplies \(M\ge3\),
\(2\le d=p-M<M\),
\(E=M(p+1)-dq>0\), and the absence of a representation
\(E=a+bp+cq\) with \(0\le a,b,c\le M\). The high-abundance orbit argument
then yields (1). Thus (2) is an established formal input to the new argument,
not an additional conjecture.

The rest of this note proves that
\[
 D=\{k\in\mathbb N:\mathcal O(2^{k+1}-1)\}
\]
has upper Banach density zero. Since \(B\subseteq D\), this proves the
theorem. The stronger arithmetic assertion about \(D\) does not mention
weirdness.

## 3. A fractional cube-root window

Suppose (1) holds. Then
\[
 t+\frac13 < (M+1)^{1/3}<t+\frac12. \tag{3}
\]

For the lower bound, expand \((t+1/3)^3\) and compare it with
\(M+1\ge t^3+t^2+t+1\).

For the upper bound, first take \(t\ge3\) and set
\[
 C=t^3+\frac32t^2+\frac38t.
\]
The identity
\[
 C^2-[t(t+1)]^3=\frac{t^2(8t+9)}{64}>0
\]
and the positivity of \(M,C\) give \(M<C\). Moreover,
\[
 C+1\le (t+1/2)^3
\]
because the difference on the right is \((3t-7)/8\ge0\).
Consequently \(M+1<(t+1/2)^3\). If \(t=2\), (1) forces the integer
\(M=14\), and \(M+1=15<(5/2)^3\). This proves (3).

The Lean file `DyadicPairPolynomial.lean` verifies the equivalent cubed
inequalities
\[
 (3t+1)^3<27(M+1),\qquad8(M+1)<(2t+1)^3.
\]
Its proof uses integer polynomial inequalities; the preceding real-variable
argument is an independent verification of the same window.

## 4. Two obstructions give one of finitely many cubics

Fix an integer \(A\ge2\), and suppose both \(M\) and
\[
 N=A^3(M+1)-1
\]
are obstructed, with witnesses \(t,u\), respectively. Apply (3) at both
cores. Since \((N+1)^{1/3}=A(M+1)^{1/3}\), the integer
\[
 b=u-At
\]
satisfies
\[
 \frac{2A-3}{6}<b<\frac{3A-2}{6}. \tag{4}
\]
In particular, \(0<b<A\). There are therefore only finitely many possible
\(b\) for each fixed \(A\). For some small \(A\) the interval contains no
integer, in which case there are no paired obstructions.

Write
\[
 M=ts,\qquad N=uR,
\]
with integral \(s,R\), and set
\[
 e=s-t^2,\qquad c=A^2s-Abt-R.
\]
The lower bound in (1) gives \(e\ge0\). From
\(s^2<t(t+1)^3<(t^2+2t)^2\), using \(s>0\), we obtain \(e\le2t\).
An exact expansion now gives
\[
 (At+b)c=A^2be-Ab^2t-A^3+1. \tag{5}
\]

The coefficients in (5) imply bounds independent of \(M,t\):
\[
 -A^2-b^2<c<2Ab,\qquad c+b^2<3Ab. \tag{6}
\]
For clarity, multiply the first two desired inequalities by \(At+b>0\).
Their positive differences are, respectively,
\[
 (At+b)(c+A^2+b^2)
  =A^2be+A^3(t-1)+A^2b+b^3+1>0,
\]
and
\[
 (At+b)(2Ab-c)
  =A^2b(2t-e)+2Ab^2+Ab^2t+A^3-1>0.
\]
The last inequality in (6) follows from \(b^2<Ab\).

Multiply (5) by \(t\), substitute \(M=t^3+te\), and rearrange. This yields
\[
 A^2b(M+1)=Q_{A,b,c}(t), \tag{7}
\]
where
\[
 Q_{A,b,c}(X)=A^2bX^3+A(c+b^2)X^2+(bc+A^3-1)X+A^2b. \tag{8}
\]
For fixed \(A\), (4) and (6) give only finitely many integer pairs
\((b,c)\), hence finitely many integer polynomials in (8).

This entire bounded-polynomial reduction is proved in
`DyadicPairPolynomial.paired_cores_bounded_polynomial`. In particular, its
conclusion contains all coefficient bounds required here and the exact
cleared-denominator identity (7).

## 5. Each admissible cubic has at least two distinct roots

The leading and constant coefficients of \(Q=Q_{A,b,c}\) are the same
positive integer \(A^2b\). The normalized polynomial is
\[
 \frac{Q(X)}{A^2b}=X^3+\alpha X^2+\beta X+1,
 \qquad \alpha=\frac{c+b^2}{Ab}<3. \tag{9}
\]
Suppose this rational monic cubic had only one distinct complex root
\(\rho\). Then it would be \((X-\rho)^3\). Its quadratic coefficient
gives \(\rho=-\alpha/3\in\mathbb Q\). Its constant term gives
\(-\rho^3=1\), so \(\rho=-1\) and \(\alpha=3\), a contradiction.

Thus \(Q\) has at least two distinct roots. A double root is allowed; neither
squarefreeness nor a nonzero discriminant is needed in the theorem used below.
No assertion that the linear or quadratic coefficient is nonzero is required.

## 6. The published Diophantine input

Theorem 2.2 of Bugeaud–Evertse–Győry applies to an integer polynomial with at
least two distinct roots and a finite nonempty prime set \(S\). It provides
positive effective constants \(\kappa_1,\kappa_2\) such that, whenever
\(f(x)\ne0\),
\[
 [f(x)]_S\le\kappa_2|f(x)|^{1-\kappa_1}. \tag{10}
\]
Here \([m]_S\) is the product of the prime powers in \(|m|\) whose primes
belong to \(S\). The exact result is on PDF page 3 of
[arXiv:1708.08290](https://arxiv.org/pdf/1708.08290). Their Theorem 2.1 has a
stronger restriction on roots and is not the theorem being invoked.

Fix any admissible \(A,b,c\), and let \(S\) consist of the prime divisors of
\(2A^2b\). This set is finite and contains 2. If
\[
 Q(t)=A^2b\,2^{k+1},\qquad t\ge2,\quad k\ge0, \tag{11}
\]
then the value is positive and all its prime factors lie in \(S\). Applying
(10), with the roots checked in Section 5, therefore gives
\[
 (A^2b\,2^{k+1})^{\kappa_1}\le\kappa_2.
\]
As \(\kappa_1>0\), this bounds \(k\). Hence, for fixed admissible
\(A,b,c\), there are only finitely many exponents \(k\) represented by
(11). One need not separately infer a bound on \(t\) to obtain the required
finiteness of exponents.

This proves precisely the proposition named `CubicValueFiniteness` in
`DensityOneReduction.lean`, including its quantification over every integer
\(A\ge2\), not just powers of two. This deduction, including the use of
(10), is presently a paper proof; no Lean proof of that proposition is included.

## 7. Finitely many paired exceptions at every fixed spacing

Fix \(r\ge1\) and put \(A=2^r\). For the dyadic cores,
\[
 M_{k+3r}=2^{k+3r+1}-1=A^3(M_k+1)-1. \tag{12}
\]
If \(k,k+3r\in D\), Sections 4–6 imply (11) for one of the finitely many
admissible pairs \((b,c)\). Each pair yields finitely many \(k\), so
\[
 \{k:k\in D,\ k+3r\in D\}\text{ is finite}. \tag{13}
\]
In particular, the same statement holds with \(D\) replaced by \(B\).

The scale \(A=2^r\) is fixed while \(k\) varies. Bounds are allowed to
depend on \(r,b,c\). The proof never assumes a bound uniform over all
spacings. Only finite unions are used at each stage.

Because the constants in the cited S-part theorem are effective, this
argument gives, in principle, a computable bound on the last paired obstruction
at each fixed spacing. No numerical value of such a bound has been calculated
here, and no practical search threshold is asserted.

The exact transfer from bad weird exponents to (11) is proved in
`DyadicPairPolynomialBridge.bad_pair_bounded_polynomial`. The finite union
from an explicit `CubicValueFiniteness` parameter is proved in
`DensityOneReduction.finite_bad_pairs_of_cubic_finiteness`.

## 8. Uniform density zero from finite fixed-spacing pairs

Let \(D\subseteq\mathbb N\) satisfy (13), and fix any positive integer
\(R\). There is a threshold \(T_R\) beyond every exceptional pair at
spacings \(3,6,\ldots,3R\), because there are only finitely many such pairs
in their finite union.

Every interval of \(3R\) consecutive integers starting at or beyond \(T_R\)
contains at most three members of \(D\). Otherwise two of at least four
members have the same residue modulo 3. Their positive difference is \(3r\)
with \(1\le r\le R\), contradicting the choice of \(T_R\).

For any starting point \(a\ge0\) and length \(H\ge1\), partition the part
of \([a,a+H)\) beyond \(T_R\) into consecutive blocks of length \(3R\)
and at most one shorter block. The finite prefix contributes at most \(T_R\).
Thus
\[
 \#(D\cap[a,a+H))\le T_R+\frac{H}{R}+3. \tag{14}
\]
Taking the supremum over \(a\), then the upper limit as \(H\to\infty\),
gives an upper Banach density of at most \(1/R\). Since \(R\) is arbitrary,
that density is zero. Applying this to \(D\), and then to its subset \(B\),
proves the theorem.

For ordinary initial-interval counts, the Lean file `ThinShiftDensity.lean`
proves the exact formulation
\[
 \forall n\ge1\ \exists L_0\ \forall L\ge L_0:\quad
 n\,\#(B\cap[0,L))\le L.
\]
This is equivalent to natural density zero. The equivalence with a real
`Tendsto` limit is explained mathematically; it is not itself a claimed Lean
theorem in the current files.

The subsequently verified `UniformDensityOne.lean` proves the translated
version with the exact quantifiers
\[
 \forall n\ge1\ \exists L_0\ \forall L\ge L_0\ \forall x\ge0:\quad
 n\,\#\{0\le j<L:x+j\in B\}\le L.
\]
Its final theorem retains `CubicValueFiniteness` as an explicit parameter.

### General geometric cores

The arithmetic argument has the following broader consequence.

**Corollary.** For every fixed integer base \(g\ge2\) and fixed positive
integer \(C\), the set
\[
 D_{g,C}=\{n\ge0:\mathcal O(Cg^n-1)\}
\]
has upper Banach density zero.

Indeed, for paired exponents \(n,n+3r\), put \(A=g^r\). The two cores
again satisfy \(N=A^3(M+1)-1\), so the same bounded family (8) gives
\[
 Q(t)=A^2bC g^n.
\]
Use the finite prime set supported on \(gCA^2b\), which is nonempty because
\(g\ge2\). The S-part estimate bounds \(n\) for each fixed coefficient
pair, and Section 8 applies unchanged. No parity assumption was used in the
bounded-polynomial reduction. The original dyadic case is \(g=2,C=2\).

The fixed multiplier \(C\) and general-base statement are additional paper
corollaries of the reviewed argument. The current Lean finiteness interface
is specific to the dyadic values \(A^2b2^{k+1}\); these general-base
corollaries are not labeled fully formalized.

## 9. Formal verification boundary

| Component | Status in this session |
| --- | --- |
| Failure of the high-abundance cubic bound implies (1) | Previously kernel-checked in the PrimeCore/NearCube development. |
| Fractional window, bounded offsets, bounded coefficients, identity (7) | Kernel-checked in `DyadicPairPolynomial.lean`. |
| Exact dyadic index relation (12) and transfer from actual bad exponents | Kernel-checked in `DyadicPairPolynomialBridge.lean`. |
| Finite coefficient unions and density-one implication | Kernel-checked in `DensityOneReduction.lean`, with `CubicValueFiniteness` as an explicit parameter. |
| Counting theorem from finite fixed-spacing pairs | Kernel-checked in `ThinShiftDensity.lean`, with pair finiteness as an explicit parameter. |
| Root condition and BEG application establishing `CubicValueFiniteness` | Independently reviewed paper proof in Sections 5–6; not formalized. |
| Uniform translated-interval strengthening (14) | Kernel-checked in `UniformDensityOne.lean`, with the same explicit finiteness parameter. |
| General geometric cores \(Cg^n-1\) | Paper corollary above; not a new fully formalized Lean theorem. |

The checked final reduction and counting theorems use only `propext`,
`Classical.choice` and `Quot.sound`. Such an axiom audit verifies the stated
conditional implications. It does **not** supply a proof of their explicit
finiteness parameter.

There is no `axiom` declaration for a new Diophantine theorem and no claim that
the published BEG proof has been imported into Lean. The appropriate description
is **an unconditional paper theorem with a machine-checked reduction to one
precisely isolated published Diophantine input**.

## 10. Prior-art comparison and publication wording

The S-part estimate and its finiteness consequence are classical inputs, not
new results of this project. BEG explicitly relate their theorem to work of
Gross and Vincent (2013). The proposed new contribution is the application of
that finiteness machinery to the bounded cubic family forced by paired
near-cube obstructions, and the resulting uniform abundance theorem for almost
all exponents.

Iannucci's 2015 paper studies the same family \(2^kpq\), giving the quadratic
bound \(M<E<M(M+1)\) and conjecturing the sharper quadratic bound
\(E<(M+1)(M+2)/3\), in Section 3, equations (5)–(6). The present assertion
has the retained condition \(E\ge q\), an \(M^{5/3}\) abundance scale, and
an exceptional set of exponents of density zero.

Benkoski–Erdős's positive density theorem concerns weird integers, not the
set of exponents for which a uniform abundance inequality holds. The two
density statements concern different populations.

Focused primary-source searches on 2026-11-30 for combinations of “weird
numbers”, “S-unit”, “S-parts”, “Bugeaud”, “Ridout”, “density one”, “almost all
exponents”, “near-cube” and “cubic abundance” did not identify this exact
application. The primary papers inspected likewise did not contain it.
This is evidence from a limited review, not an exhaustive priority certificate.

Suggested wording:

> Using a polynomial S-part theorem of Bugeaud, Evertse and Győry, we prove
> that the exponents at which a high-abundance weird number of the form
> \(2^kpq\) can violate \(E^3<(2^{k+1}-1)^5\) form a set of upper Banach
> density zero. The elementary reduction to a finite family of cubic equations
> and the counting implication have been verified in Lean; the external
> Diophantine finiteness theorem has not been formalized in this development.

## References

1. Y. Bugeaud, J.-H. Evertse and K. Győry, *S-parts of values of univariate
   polynomials, binary forms and decomposable forms at integral points*,
   arXiv:1708.08290, Theorem 2.2, PDF page 3. The application allows multiple
   roots and requires at least two distinct roots.
   https://arxiv.org/abs/1708.08290 ; https://arxiv.org/pdf/1708.08290 .
2. S. Gross and A. Vincent, *On the factorization of f(n) for f(x) in Z[x]*,
   International Journal of Number Theory 9 (2013), 1225–1236. This is the
   predecessor cited as reference [10] and Theorem A in [1]; its original text
   was not separately needed for the present application.
3. D. E. Iannucci, *On primitive weird numbers of the form 2^k pq* (2015),
   Section 3, equations (5)–(6).
   https://arxiv.org/abs/1504.02761 .
4. S. J. Benkoski and P. Erdős, *On Weird and Pseudoperfect Numbers*,
   Mathematics of Computation 28 (1974), 617–623.
   https://www.renyi.hu/~p_erdos/1974-24.pdf .
5. Prior formal research archive, commit
   `1b336a16f104e26ce73e92331e618413c7c11a27`,
   `research/weird470-refinements/lean/PrimeCoreAbundance.lean`, especially
   `supercritical_has_near_cube_divisor`.
   https://github.com/parton69/open-math-agents/blob/1b336a16f104e26ce73e92331e618413c7c11a27/research/weird470-refinements/lean/PrimeCoreAbundance.lean .

The mathematical review found no gap in the specified argument. It does not
replace independent journal review or the remaining formalization of the
Diophantine input.
