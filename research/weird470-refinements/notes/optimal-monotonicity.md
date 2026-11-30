# Polynomial monotonicity for the optimal abundance bound

This is the supporting algebra formalized in `OptimalMonotonicity.lean`,
namespace `WeirdAbundance.OptimalMonotonicity`. It uses integer
cross-multiplication throughout and imports no calculus.

## Affine comparison

Suppose $E_0,M_0,A,t,u$ are nonnegative integers and
$3AM_0\le5tE_0$. Then

\[
 (E_0+Au)^3M_0^5\le E_0^3(M_0+tu)^5.
\]

Write $x=tE_0$ and $y=AM_0$. The difference between the right and left sides is

\[
\begin{aligned}
 &E_0^2M_0^4(5x-3y)u
 +E_0M_0^3(10x^2-3y^2)u^2\\
 &\quad+M_0^2(10x^3-y^3)u^3
 +5E_0^3M_0t^4u^4+E_0^3t^5u^5.
\end{aligned}
\]

Every coefficient is nonnegative. For the only two coefficients that need
explanation, the exact identities are

\[
\begin{aligned}
3(10x^2-3y^2)&=(5x-3y)(5x+3y)+5x^2,\\
27(10x^3-y^3)&=(5x-3y)(25x^2+15xy+9y^2)+145x^3.
\end{aligned}
\]

The exported theorem is `affine_cube_fifth_decreases`. Nonnegativity, rather
than strict positivity, suffices for this general polynomial statement.

## The d endpoint

Set

\[
A=(t+1)B-1,\quad
E(d)=Ad+B^2+B,\quad M(d)=td+B.
\]

For $t\ge2$, $B\ge t+2$, and $d\ge B+1$, the ratio $E(d)^3/M(d)^5$ is at
most its value at $d=B+1$. To apply the affine theorem, take

\[
E_0=(t+2)B^2+(t+1)B-1,\quad M_0=(t+1)B+t,\quad u=d-B-1.
\]

The slope condition follows from

\[
5tE_0-3AM_0
=2tA(B+1)+(2t-3)B^2+(5t+3)B\ge0.
\]

The exported theorem `d_endpoint` states the comparison directly as an
inequality between the cross-multiplied integer powers.

## The B endpoint

Let

\[
F(B)=(t+2)B^2+(t+1)B-1,\qquad G(B)=(t+1)B+t.
\]

For $t\ge2$ and $1\le B\le C$,

\[
\begin{aligned}
F(C)G(B)^2-F(B)G(C)^2
={}&(C-B)\bigl[(t+1)(t^2+2t-1)BC\\
&+(t^3+3t^2+2t+1)(B+C)+t(t+1)(t+2)\bigr]\ge0.
\end{aligned}
\]

Therefore $F(B)/G(B)^2$ is nonnegative and nondecreasing. Since $G(B)$ is
positive and nondecreasing, the same is true of
$F(B)^3/G(B)^5=(F(B)/G(B)^2)^3G(B)$. The formal proof cubes the first
cross-multiplied inequality, uses $G(B)\le G(C)$, and cancels the positive
factor $G(B)$; no division is required.

The exported theorems are `endpoint_square_ratio_increases` and
`endpoint_ratio_increases`. The latter has exactly the endpoint comparison
required by `OptimalPositive.lean`.

## Verification

All four exported theorems compiled without warnings with Lean 4.33.1,
`autoImplicit=false`, and `relaxedAutoImplicit=false`. The audit checks all
four axiom sets and three exact statement guards; every check passed. The
axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

Source SHA-256:
`c1f05410739e8fe40c0c1a4f871bb8dde833fb660669f5206a7925c8c9eb79be`.

The source is 143 lines. `OptimalPositive.lean` has already successfully
compiled against these specialized comparisons. All previously verified
abundance and odd-number certificate modules remain unchanged.
