# Localization at the optimal arithmetic cubic scale

For an actual weird number \(n=2^k p q\), where \(k\ge1\) and \(p<q\) are odd primes, put

\[
M=2^{k+1}-1,\qquad d=p-M,\qquad E=\sigma(n)-2n,
\qquad C_* = \frac{388697347592000}{368484741360099}.
\]

The newly formalized dichotomy says that either

\[
E<q,\qquad (d+1)E<M(M+d+1),
\]

or

\[
q\le E,\qquad E^3\le C_*M^5.
\]

For every integer \(r\ge1\), `OptimalStability.lean` proves the following consequences.

1. If \(C_*r^3<M\) and \(rE\ge M^2\), then \(E<q\) and \(d<r\).
2. If \(C_*r^3<M\) and \(r\le d+1\), then \(rE<M(M+r)\).

The scale inequality is **strict**. The sharp cubic bound is non-strict, so equality at the scale is not covered by this proof. The constant is optimal for the unrestricted divisor-block cubic problem; no claim is made that this localization threshold is itself optimal, or that the constant is optimal among actual weird numbers.

## Proof

In the cubic alternative, cubing \(M^2\le rE\) yields
\(M^6\le r^3E^3\le C_*r^3M^5<M^6\), a contradiction. Hence \(E<q\). Because \(C_*>1\) and the variables are integers, the scale implies \(M\ge r^3+1\ge r^2+r\). Combining the elementary bound with \(M^2\le rE\) gives
\((d+1)(M-r)<rM\). If \(d\ge r\), this contradicts \(M\ge r^2+r\).

For the tail estimate, suppose \(rE\ge M(M+r)\). The first result again forces \(E<q\); the assumed lower bound also gives \(E>M\). Multiplying \(r\le d+1\) by \(E-M>0\), then using \((d+1)E<M(M+d+1)\), contradicts \(rE\ge M(M+r)\).

## Formalization and verification

The module imports the verified `OptimalAbundance` result, preserves the previous stability modules, and exports:

- `WeirdAbundance.OptimalStability.of_dichotomy`;
- `WeirdAbundance.OptimalStability.tail_bound`;
- `WeirdAbundance.OptimalStability.weird_large_abundance_localizes`;
- `WeirdAbundance.OptimalStability.weird_tail_bound`.

The first two theorems work directly over integer variables with the stated dichotomy. The last two are bridges using Mathlib's actual `Nat.Weird` predicate and the divisor sum defining \(E\).

The source and `AuditOptimalStability.lean` both compile under Lean 4.33.1, with one thread and a 2000 MB memory cap. The audit disables automatic implicit variables, checks all four full theorem statements, and reports only `propext`, `Classical.choice`, and `Quot.sound` for every exported theorem and statement guard. No admissions, custom axioms, or native-decision trust are used.

An independent semantic review of `OptimalAbundance.lean` confirmed the sign split, transfer from the arithmetic model to actual weird numbers, and the exact attaining tuple. Its optimality assertion concerns the unrestricted arithmetic model; the attaining tuple \((M,d,p,q,E)=(819,82,901,8119,72980)\) is not an actual weird-prime tuple.
