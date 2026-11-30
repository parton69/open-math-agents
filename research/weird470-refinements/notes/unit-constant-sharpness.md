# Integral sharpness of coefficient one on dyadic cube-minus-one cores

The existing arithmetic family has

\[
M=x^3-1,
\]

\[
E=x^5-21x^4-129x^3+18x^2-332x-3536,
\]

with the other parameters supplied by `DyadicFamily.lean`. For every integer \(x\ge32\), its parameters satisfy the divisor-block conditions and \(E\ge q\). Taking \(x=2^m\), \(m\ge5\), gives a genuine dyadic core \(M=2^{3m}-1\). The construction does not require or assert primality of the other two factors.

The new unit upper bound for cube-minus-one cores is best possible in this arithmetic class. A proof using only integer inequalities proceeds as follows.

For \(x\ge32\),

\[
E\ge x^5-26x^4.
\]

Indeed, the difference has the positive-coefficient expansion

\[
E-(x^5-26x^4)
=5u^4+511u^3+18354u^2+259892u+1020080,
\qquad u=x-32\ge0.
\]

The lower comparison is positive, so cubing preserves it. The exact identity

\[
(x^5-26x^4)^3
=x^{15}-78x^{14}+676x^{12}(3x-26)
\]

then gives

\[
E^3>x^{15}-78x^{14}.
\]

Let \(b\ge1\) be an integer and choose \(x>78b\). Since \(M^5<x^{15}\),

\[
(b-1)M^5
\le(b-1)x^{15}
<b(x^{15}-78x^{14})
<bE^3.
\]

For any integers \(a<b\) and \(b>0\), one has \(a\le b-1\); thus this also yields \(aM^5<bE^3\), including when \(a\) is negative. A dyadic choice is always available, for example

\[
m=78b+5,\qquad x=2^m,
\]

because \(2^m>m>78b\). Consequently every rational coefficient \(a/b<1\) fails at a member of the dyadic arithmetic family.

The formal statement says that any coefficient \(a/b\), \(b>0\), valid for all admissible block-free tuples with core \(2^{3m}-1\) must satisfy \(a\ge b\). Together with the strict upper bound \(E^3<M^5\) on these cores, this establishes coefficient one as an unattained supremum in the arithmetic model. It does not establish coefficient optimality for actual weird numbers with prime factors, or infinitely many prime pairs in the family.

## Formal verification

`UnitConstantSharpness.lean` and `AuditUnitConstantSharpness.lean` both compile under Lean 4.33.1 using one direct Lean process with a 2400 MB cap. All six exported results and all three explicit statement guards depend only on `propext`, `Classical.choice`, and `Quot.sound`. The guards disable automatic implicit variables. There are no admissions, added axioms, or native-decision trust. Three harmless unused-cast simp warnings occur in the source build.

The independent `PrimeCoreAbundance` module and its audit have also passed, so the upper and lower halves of coefficient-one optimality are both formally checked. The common lower-error lemma has additionally been reused in the independently audited `SquareRootSharpness` module.
