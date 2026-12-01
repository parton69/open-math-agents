# Arbitrarily small quadratic abundance coefficients on exponent progressions

Prepared for Maurizio Parton, 30 November 2026.

Throughout, a weird number is abundant and not semiperfect. We consider actual
weird numbers

\[
n=2^k p q,\qquad 1\le k,\qquad 2<p<q\text{ prime},
\]

and write

\[
M=2^{k+1}-1,\qquad E=\sigma(n)-2n>0.
\]

## Main consequence

For **each positive integer \(r\)** there is an explicit infinite arithmetic
progression of binary exponents \(k\) such that every weird number of this form
with exponent in that progression satisfies

\[
\boxed{rE<M^2.}
\]

One deliberately coarse explicit progression is

\[
\begin{aligned}
L&=(2r+4)!,\\
k_t&=L\bigl(t+64(2r)^3+1\bigr)+1,\qquad t=0,1,2,\ldots.
\end{aligned}
\]

Its step \(L\) is positive, so its exponents are distinct and unbounded. The
estimate is a necessary condition on any weird numbers at these exponents.
**The theorem does not assert that any weird number exists on the progression.**
In particular, it does not prove the infinitude of primitive weird numbers or
settle either part of Erdős problem 470.

This consequence combines the new quantitative abundance dichotomy and its
stability corollary with a standard elementary prime-gap construction. The
Euler/factorial construction itself is not claimed as novel.

## Elementary prime-free intervals after powers of two

For arbitrary nonnegative integers \(R,t\), put

\[
L=(R+4)!,\qquad N=L(t+1)+2,\qquad T=2^N.
\]

Then **every integer in the closed interval \([T,T+R]\) is composite**.

Indeed, let \(0\le j\le R\). If \(j\) is even, \(T+j\) is even and greater than
two. If \(j\) is odd, set \(m=j+4\). This is an odd integer greater than one, so
\(\gcd(2,m)=1\). Euler's theorem gives

\[
2^{\varphi(m)}\equiv1\pmod m.
\]

Because \(1\le\varphi(m)\le m\le R+4\), the totient divides \((R+4)!\). Hence

\[
T=2^{L(t+1)+2}\equiv4\pmod m,
\qquad T+j\equiv j+4=0\pmod m.
\]

Finally, \(1<m<T+j\), since \(T>4\). Thus \(m\) is a proper nontrivial divisor.
The use of \(t+1\) guarantees \(N\ge3\), avoiding the exceptional initial power
\(2^2\).

No prime distribution theorem or hypothesis is used. The modulus \(m\) need
not be prime, and the factorial is chosen only as an explicit common multiple
of all relevant totients.

## Transfer to abundance bounds

For weird \(2^k p q\), the standard smaller-prime lower bound gives
\(p\ge2^{k+1}\). If \(k+1=N\) is the progression above, the prime-free interval
forces

\[
p>2^N+R,\qquad p-M+1\ge R+3.
\]

The independently formalized stability theorem says that, whenever \(s\ge1\),
\(M>64s^3\), and \(s\le p-M+1\),

\[
sE<M(M+s).
\]

Taking \(R=s\) therefore gives, for every \(t\ge64s^3\),

\[
sE<M(M+s),\qquad
k=(s+4)!(t+1)+1.
\]

The scale condition follows without a numerical exponential calculation:
\((s+4)!\ge1\), and the elementary inequality \(N<2^N\) implies
\(2^N>64s^3+1\). Thus \(M>64s^3\).

For the pure quadratic conclusion, take \(s=2r\) and replace \(t\) by
\(t+64(2r)^3\). The same scale estimates give \(M>2r\). Consequently

\[
2rE<M(M+2r)<2M^2,
\]

which yields \(rE<M^2\). All inequalities in the conclusion are strict.

## Formal statements

The Lean module is `GeneralProgressions.lean`, in namespace
`WeirdAbundance.GeneralProgressions`.

| Theorem | Content |
| --- | --- |
| `factorial_power_one` | Euler congruence at the factorial exponent |
| `no_prime_offset` | Every offset \(0\le j\le R\) is nonprime |
| `prime_gap` | Any prime at least \(T\) is strictly greater than \(T+R\) |
| `weird_abundance_reciprocal` | \(sE<M(M+s)\) after an explicit threshold |
| `weird_abundance_arbitrarily_small` | \(rE<M^2\) for every exponent in the explicit shifted progression |

The statements use Mathlib's actual `Nat.Weird`, ordinary prime hypotheses,
and the integer divisor-sum expression for \(E\). They do not assume an abstract
residue predicate in place of weirdness.

`AuditGeneralProgressions.lean` repeats the full principal statements with
automatic implicit variables disabled and prints their axiom dependencies.

### Verification

The complete module and the exact-statement audit compiled successfully with
Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. Both final commands completed with
exit status zero; the module build produced no warnings. Each exported theorem
and each statement guard depends only on `propext`, `Classical.choice`, and
`Quot.sound`. There are no admissions, custom axioms, or `native_decide` calls.

Commands, from the research Lake project:

```text
lake env lean -M 2500 -j 1 -o .lake/build/lib/lean/GeneralProgressions.olean GeneralProgressions.lean
lake env lean -M 2500 -j 1 AuditGeneralProgressions.lean
```

Verified source SHA-256:
`7e5ae8a3567d5f263ec6cc19fc01651e4ad7d29082d4ee6247e822da80bac418`.
The audit output is saved in `general_progressions_audit.log`.

## Scope and novelty

The reviewed papers by Iannucci, Pajunen, Melfi, and
Amato–Hasler–Melfi–Parton do not explicitly state arbitrary reciprocal quadratic
abundance bounds on progressions of binary exponents. This is a limited
literature comparison, not an exhaustive guarantee of novelty. The elementary
prime-free progression is classical; the research contribution is its
consequence through the newly proved abundance dichotomy and stability result.

The progression is not optimized. Its enormous initial exponent is useful for
an unconditional quantified theorem, not for efficient numerical searches.
