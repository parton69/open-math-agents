# Unique equality case and strict bound for actual weird numbers

Let

\[
D=368484741360099=819^5,\qquad
N=388697347592000=72980^3,\qquad C_*=N/D.
\]

## Exact equality classification

Under the unrestricted arithmetic hypotheses

\[
M\ge3,\quad 2\le d<M,\quad p=M+d<q,\quad
E=M(p+1)-dq>0,\quad E\ge q,
\]

and the divisor-block condition

\[
\nexists a,b,c\in\mathbb Z:\quad
0\le a,b,c\le M,\qquad E=a+bp+cq,
\]

the optimal estimate \(DE^3\le NM^5\) has exactly one equality tuple:

\[
DE^3=NM^5
\quad\Longleftrightarrow\quad
(M,d,p,q,E)=(819,82,901,8119,72980).
\]

This strengthens the previous attainment result to uniqueness. No parity, primality, or dyadic assumption is imposed on this arithmetic statement.

## Proof of rigidity

The negative signed-orbit case and the positive case with \(\ell\ge2\) both satisfy \(E^3<M^5\). Since \(C_*>1\), equality at \(C_*\) can occur only in the positive case \(\ell=1\).

In that case the existing reduction gives integers \(t\ge2\) and \(B\) such that

\[
t+2\le B\le t^2,\qquad d\ge B+1,
\]

\[
M=td+B,\qquad
E=((t+1)B-1)d+B^2+B.
\]

Replacing \(d\) by \(B+1\) increases the cubic/fifth ratio strictly unless \(d=B+1\). The proof uses an exact polynomial cross-difference with nonnegative coefficients; when the shift is positive, its fifth-degree term is positive. At the endpoint, increasing \(B\) increases the ratio strictly. This follows from the existing comparison of the quadratic numerator over the square of its linear denominator, together with strict growth of that denominator.

Therefore equality in the final optimal bound forces equality in both comparisons. The sharp-family theorem then gives \(t=9\), while strictness forces \(B=t^2=81\) and \(d=B+1=82\). Substitution gives the unique tuple displayed above.

## Consequence for actual weird numbers

For an actual weird number \(n=2^kpq\), where \(k\ge1\) and \(p<q\) are odd primes, put

\[
M=2^{k+1}-1,\qquad E=\sigma(n)-2n.
\]

If \(E\ge q\), then

\[
\boxed{\;368484741360099\,E^3<388697347592000\,M^5.\;}
\]

Indeed, the only arithmetic equality tuple has \(p=901=17\cdot53\), contradicting primality. The module also states the complete actual-weird dichotomy: either \(E<q\) with the elementary offset-dependent quadratic bound, or \(E\ge q\) with the strict cubic bound above.

The restriction \(E\ge q\) is essential to the stated cubic estimate. The coefficient is optimal in the unrestricted arithmetic model; these results do not assert that it is optimal among actual weird numbers, nor that actual weird tuples approach it.

## Inclusive localization scale

The separate module `OptimalEqualityStability.lean` gives, for every integer \(r\ge1\),

\[
C_*r^3\le M,\quad rE\ge M^2
\quad\Longrightarrow\quad E<q\text{ and }p-M<r,
\]

and

\[
C_*r^3\le M,\quad r\le p-M+1
\quad\Longrightarrow\quad rE<M(M+r).
\]

The passage from an inclusive to a strict scale already follows from parity: \(Nr^3\) is even, whereas \(DM\) is odd. Thus equality in \(Nr^3\le DM\) is impossible for the actual dyadic value of \(M\). This short corollary does not require attributing a further improvement to the equality classification. The earlier `OptimalStability.lean` arithmetic theorem, with a strict scale and a non-strict cubic alternative, is preserved unchanged.

## Lean verification

Both modules and their dedicated audit files compile under Lean 4.33.1 with one thread and a 2000 MB cap. The audits disable automatic implicit variables, check the complete principal theorem statements, and print the dependencies of all exported results. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`; there are no admissions, custom axioms, or native-decision trust.

Principal exports in `WeirdAbundance.OptimalEquality` are `positive_equality`, `equality_iff`, `block_free_strict_of_smaller_factor_ne`, `weird_abundance_subquadratic_strict`, and `weird_strict_dichotomy`. The supporting strict monotonicity and equality-transfer lemmas are also exported and audited.

The inclusive-scale exports in `WeirdAbundance.OptimalEqualityStability` are `scale_strict_of_odd`, `weird_large_abundance_localizes`, and `weird_tail_bound`.

An independent scientific review by the literature agent confirmed the hypotheses, equality propagation, rigidity of both comparisons, the actual `Nat.Weird` bridge, and the distinction between arithmetic optimality and a strict bound for actual prime tuples.
