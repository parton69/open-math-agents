# A unit cubic bound from the arithmetic of the core

Work in the divisor-block model with

\[
M\ge3,\quad 2\le d<M,\quad p=M+d<q,\quad
E=M(p+1)-dq>0,
\]

and no representation \(E=a+bp+cq\) with integer coefficients \(0\le a,b,c\le M\). Throughout the cubic results below, **\(E\ge q\) is an explicit hypothesis**.

## Near-cube divisor obstruction

If \(E^3\ge M^5\), there is an integer \(t\) such that

\[
2\le t<M,\qquad t\mid M,
\]

\[
\boxed{\quad t^3+t^2+t\le M,
\qquad M^2<[t(t+1)]^3.\quad}
\]

The signed-orbit analysis proves this without primality or dyadic assumptions. Its negative branch and the positive branch with \(\ell\ge2\) already satisfy \(E^3<M^5\). In the remaining positive branch \(\ell=1\), write

\[
B=ht+r+1,\quad 1\le h\le r<t,\quad
d\ge B+1,
\]

\[
M=td+B,\qquad E=((t+1)B-1)d+B^2+B.
\]

If \(h\le t-2\), then \(B\le t^2-t\). The previously established monotonic comparisons reduce the cubic/fifth ratio to the endpoint

\[
G=(t+1)(t^2-t)+t=t^3,
\]

\[
F=(t+2)(t^2-t)^2+(t+1)(t^2-t)-1
=t^5-2t^3+2t^2-t-1<t^5.
\]

That endpoint satisfies \(F^3<G^5\), contradicting supercriticality. Consequently \(h=r=t-1\), \(B=t^2\), and

\[
M=t(d+t),\qquad d\ge t^2+1.
\]

This proves divisibility and the lower bound. The earlier estimate \(E<t(t+1)M\), together with \(M^5\le E^3\), gives the strict upper bound.

The interval also implies

\[
t^3<M<(t+1)^3,
\]

so at most one integer \(t\) can satisfy it: \(\lfloor\sqrt[3]{M}\rfloor\). This makes the obstruction particularly cheap to test computationally.

## Three classes of cores with coefficient one

The obstruction proves \(E^3<M^5\) for each of the following classes.

### Prime cores

A prime \(M\) has no proper divisor \(t\ge2\).

### Prime-power cores

The upper interval bound gives \(M<2t^3\) for \(t\ge2\), since \((t+1)^3<4t^3\). Thus a witness would satisfy \(t^3<M<2t^3\). If \(M=P^a\) is a prime power and \(t\mid M\), then \(t=P^b\). The first strict inequality implies \(a\ge3b+1\), hence \(M\ge P t^3\ge2t^3\), a contradiction.

### Cores one less than a cube

Suppose \(M=x^3-1\), with \(x\ge2\). The lower interval bound forces \(t\le x-1\). The upper bound would then imply

\[
(x^3-1)^2<[x(x-1)]^3,
\]

whereas

\[
(x^3-1)^2-[x(x-1)]^3
=x^3(3x^2-3x-1)+1>0.
\]

## Actual weird numbers

For a weird number \(n=2^kpq\), \(k\ge1\), with odd primes \(p<q\), put

\[
M=2^{k+1}-1,\qquad E=\sigma(n)-2n.
\]

If \(E\ge q\), then the strict unit bound

\[
\boxed{E^3<M^5}
\]

holds whenever either \(M\) is prime or \(3\mid k+1\). The latter case uses \(x=2^{(k+1)/3}\) and provides an infinite progression of exponents, with no assertion that weird numbers exist at all those exponents.

The high-excess qualification cannot be dropped. For example, \(2^6\cdot131\cdot3373\) has \(M=127\), \(E=3272<3373=q\), and \(E^3>M^5\). Its weirdness follows from the small-excess residue criterion: \(E\bmod131=128>M\). This example belongs to the other branch of the abundance dichotomy.

## Computational exploration

The exact script `explore_math/near_cube_core_scan.py` checks the unique possible cube-root divisor for cores \(2^N-1\). For \(2\le N\le5000\), 563 exponents satisfy both interval inequalities, but none of their candidate roots divides the core. Hence no supercritical obstruction occurs in this finite exponent range. This is an exact-arithmetic computational observation, not an unbounded theorem or a Lean certificate.

## Formal verification

`PrimeCoreAbundance.lean` and `AuditPrimeCoreAbundance.lean` both compile under Lean 4.33.1 with one direct Lean process and a 2400 MB cap. The audit disables automatic implicit variables, checks six complete principal theorem statements, and reports only `propext`, `Classical.choice`, and `Quot.sound` for all fourteen exported results and all six statement guards. The build reports one benign unused-parameter warning in the elementary interval helper. There are no admissions, added axioms, or native-decision trust.

The mathematical derivation, including the prime-power and cube-minus-one deductions, was independently reviewed. The finite dyadic exponent scan above remains a separate computational observation; it is not included in the Lean theorem claims.
