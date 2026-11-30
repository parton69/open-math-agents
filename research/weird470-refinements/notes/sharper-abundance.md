# A constant of 3/2 in the subquadratic abundance theorem

Prepared for Maurizio Parton, 30 November 2026.

## Result

For a weird number

\[
n=2^kpq,\qquad k\ge1,\qquad p<q\text{ odd primes},
\]

put \(M=2^{k+1}-1\) and \(E=\sigma(n)-2n\). The strengthened dichotomy is

\[
\boxed{
\begin{aligned}
E<q&\quad\Longrightarrow\quad(p-M+1)E<M(p+1),\\
E\ge q&\quad\Longrightarrow\quad2E^3<3M^5.
\end{aligned}}
\]

Thus the second branch satisfies

\[
E<\sqrt[3]{3/2}\,M^{5/3},
\]

with leading constant approximately 1.144714. This replaces the preliminary
constant 4 in the corresponding bound on \(E\), or 64 in the bound on \(E^3\).
The earlier theorem and source are preserved unchanged.

The arithmetic theorem is stronger in scope: it requires only integers
\(M,d,p,q,E\) satisfying

\[
3\le M,\quad2\le d<M,\quad p=M+d<q,\quad
E=M(p+1)-dq>0,
\]

and the absence of a representation
\(E=a+bp+cq\) with \(0\le a,b,c\le M\). It assumes neither primality nor parity
nor that \(M+1\) is a power of two. The actual-weird theorem is bridged to these
hypotheses using the already formalized divisor argument.

## Common polynomial estimate

Suppose \(h,t\ge1\), \(U\ge h+2\), \(U\ge t+1\), and

\[
M\ge(t+1)(hU+1),\qquad E<(h+1)(t+1)M.
\]

Then \(2E^3<3M^5\). To prove this, write \(w=U-h-2\ge0\). The identity

\[
\begin{aligned}
3(hU+1)^2-2(h+1)^3U
={}&(h+1)^3(h-1)\\
 &+2(h+1)^2(2h-1)w+3h^2w^2
\end{aligned}
\]

has a nonnegative right side. Since \(t+1\le U\), multiplication by
\((t+1)^2\) gives

\[
2\bigl((h+1)(t+1)\bigr)^3\le3M^2.
\]

Cubing the strict bound on \(E\) finishes the argument.

## Positive residue step

Reuse the signed residue orbit from `GeneralAbundance.lean`. In the positive
case it gives integers \(h,t,\ell\ge1\), \(0\le r<t\), and a residue step \(s\)
with

\[
\begin{gathered}
q=tp+s,\qquad M=t(d+h)+\ell+r,\\
s\ge\ell(t+1),\qquad d>hs,\qquad h<\ell+r,\\
E=(ht+r+1)p-e,\qquad e>0.
\end{gathered}
\]

Keeping the integer slack in the strict inequalities gives

\[
d\ge h\ell(t+1)+1,
\qquad\ell+r\ge h+1,
\]

and therefore

\[
M\ge(t+1)\bigl(h(\ell t+1)+1\bigr).
\]

Set \(U=\ell t+1\). The inequalities
\(\ell t+1\ge\ell+t\ge h+2\) and \(\ell t+1\ge t+1\) verify the common
polynomial estimate's hypotheses. Finally, \(r+1\le t\) and \(td<M\) yield

\[
E<t(h+1)p<(h+1)(t+1)M.
\]

No finite classification is used.

## Negative residue step

Write the step as \(-u\), where \(u\ge2\). The orbit gives

\[
\begin{gathered}
q=tp-u,\quad t\ge2,\quad\ell\ge1,\quad0\le v<t,\\
M=t(d+h)-\ell+v,\quad2\ell<u,\\
E=(ht+v+1)p-e,\quad hu<e<d.
\end{gathered}
\]

Set \(a=u-\ell(t+1)\). The exact residue identity is

\[
e=d(1-a)+\ell(th-\ell+v).
\]

### Case \(a\ge1\)

The positive terminal residue gives \(h<v-\ell\), hence
\(t\ge h+\ell+2\), and also \(u\ge t+2\). These imply

\[
M\ge(t+1)\bigl(h(t+1)+1\bigr),\qquad td<M.
\]

The common polynomial estimate applies with \(U=t+1\), using the same upper
bound \(E<(h+1)(t+1)M\).

### Case \(a\le0\)

The residue identity and \(e<d\) force \(th<\ell\). Put \(H=ht\ge2\). The
integer inequalities \(\ell\ge H+1\), \(u\ge2\ell+1\), and \(hu<e<d\) give

\[
d\ge2h\ell+h+2.
\]

Consequently

\[
\begin{aligned}
M&\ge(2H-1)\ell+2H+2t\\
 &\ge2H^2+3H+3.
\end{aligned}
\]

For every integer \(H\ge2\),

\[
(2H^2+3H+3)^2>32H^3.
\]

The case \(H=2\) is immediate. For \(H\ge3\), the difference equals

\[
4(H-3)^4+28(H-3)^3+57(H-3)^2+36(H-3)+36>0.
\]

The inequalities \(2\ell<d\), \(t\ge2\), and the formula for \(M\) also give
\(3d<2M\), hence \(3p<5M\). Therefore

\[
3E<3t(h+1)p\le6Hp<10HM.
\]

Together with \(M^2>32H^3\), this yields the slightly stronger bound

\[
E^3<\frac{125}{108}M^5<\frac32M^5
\]

in this particular case. This completes both signs of the uniform theorem.

## Formalization

The source is `SharperAbundance.lean`, namespace `WeirdAbundance.Sharper`.
It imports `SmallOffset`, reuses `General.general_orbit`, and preserves
`GeneralAbundance.lean` unchanged.

Principal theorems:

- `positive_three_halves`
- `negative_three_halves`
- `block_free_subquadratic`
- `block_free_dichotomy`
- `weird_abundance_dichotomy`
- `weird_abundance_subquadratic`

The final two use Mathlib's actual `Nat.Weird` and the integer divisor-sum
expression for the excess. `AuditSharperAbundance.lean` supplies explicit full
statement guards with automatic implicit variables disabled.

The complete module compiled without warnings, and all three exact-statement
guards passed. Every exported declaration and guard depends only on
`propext`, `Classical.choice`, and `Quot.sound`; there are no admissions,
custom axioms, or `native_decide` calls. Verification used Lean 4.33.1 and
Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Commands:

```text
lake env lean -M 2500 -j 1 -o .lake/build/lib/lean/SharperAbundance.olean SharperAbundance.lean
lake env lean -M 2500 -j 1 AuditSharperAbundance.lean
```

The output is recorded in `sharper_abundance_build.log` and
`sharper_abundance_audit.log`.

Verified source SHA-256:
`d2f0ca6918bba4e912c1631704e5382d08d54631f2366ea55d80ada785e6ffd2`.

## Scope

The exponent \(5/3\) remains sharp in the arithmetic model, including in the
separately constructed family with a binary core. Primality is still an
additional hypothesis for turning those models into actual weird numbers.
The constant \(3/2\) is not asserted to be optimal. Further numerical or
analytic optimization is separate from the theorem proved here.
