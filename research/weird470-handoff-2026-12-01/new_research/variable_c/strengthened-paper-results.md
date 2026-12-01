# Additional algebraic consequences

These are complete paper arguments, independently checked in the team. Lean
coverage is listed separately in the eventual validation report.

## The quartic is irreducible for all nonnegative x

The original mod-2 proof handles all even integers x. A stronger elementary
argument covers every x>=0. Translate c=u-x-1. The quartic becomes

    G_x(u) = u^4-3(x+1)u^3+(3(x+1)^2-1)u^2
             +(2-3x^2-3x)u-1.

It has no rational root: any such root would be an integer dividing -1,
whereas G_x(1)=1 and G_x(-1)=6x^2+12x+3>0.

If the monic quartic factors over Q, Gauss's lemma therefore gives two monic
integer quadratics. Their constant terms have product -1, so they are 1 and
-1 in either order. Writing their linear coefficients a,b, the u^3 and u^2
coefficients require

    a+b = -3(x+1),
    ab = 3(x+1)^2-1.

Consequently (a-b)^2=4-3(x+1)^2, which is negative for every integer x>=1.
For x=0 the mod-2 proof applies. This exhausts the possible factor degrees.

The restriction cannot simply be dropped: at x=-1,

    Q_-1(c) = (c^2+c-1)(c^2-c+1).

The initial elimination using also the u coefficient gave
3(x+1)(3x^3+3x^2-3x+1)=0; the discriminant argument above is shorter and
uses fewer coefficient equations.

## An exact Bezout identity

Set A=x^2-xc+c^2-1. Then

    P = (x+c+1)A+1,
    (1+(x+c)A)P-AQ = 1.

Thus P_x and Q_x are comaximal in Z[c] for every integer x, and their values
are relatively prime for every pair of integer x,c. The identity also shows
directly that their reductions modulo any prime have no common root.
Symbolic computation gives resultant_c(P,Q)=-1; the Bezout identity is the
elementary proof needed for coprimality, independent of trusting that
resultant computation.

## No fixed prime divisor for any integer x

The small-prime part of the local admissibility argument does not require x
to be dyadic, positive, or even. For arbitrary integer x, use:

| Prime | Choice of c modulo the prime |
|---|---|
| 2 | 1 |
| 3 | 2-x |
| 5 | 3 |
| 7 | 0 if x is nonzero modulo7; 1 otherwise |

For2 the pair is always(1,1); for3 it is always(1,2). For5 the pairs as
x=0,1,2,3,4 are(3,3),(1,4),(2,1),(2,4),(2,2). For7, as x runs from0
through6, they are(1,3),(1,3),(3,2),(5,5),(6,1),(5,3),(1,6).
For every prime greater than7, the monic product has degree7 and therefore
does not vanish on the entire residue field.

This establishes local admissibility on all integer c. It gives no prime
values in a prescribed finite c-window by itself.
