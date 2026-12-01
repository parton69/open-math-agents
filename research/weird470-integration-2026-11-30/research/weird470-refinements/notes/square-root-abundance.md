# An intrinsic square-root bound for the abundance

Prepared for Maurizio Parton, 30 November 2026.

**Validation status:** all three modules `SquareRootAbundance.lean`, `SquareRootExample.lean`, and `SquareRootSharpness.lean` have compiled in Lean 4.33.1. All seventeen exported declarations and six independent exact statement guards passed the axiom audit, using only `propext`, `Classical.choice`, and `Quot.sound`. The mathematical argument has also passed an independent hand review.

## Statement

Let integers \(M,d,p,q,E\) satisfy
\[
3\le M,\quad2\le d<M,\quad p=M+d<q,\quad
E=M(p+1)-dq>0.
\]
Assume there are no integers \(0\le a,b,c\le M\) with \(E=a+bp+cq\). Then
\[
\boxed{E^2<Mpq.}
\]
No parity, primality or dyadic-core assumption is needed for this arithmetic theorem, and **there is no additional condition \(E\ge q\)**.

Consequently, if \(k\ge1\), \(p<q\) are odd primes and \(n=2^kpq\) is weird, then
\[
\boxed{(\sigma(n)-2n)^2<2n-pq<2n.}
\]
Here \(M=2^{k+1}-1\), so \(Mpq=2n-pq\). In particular the excess is less than \(\sqrt{2n}\). This is a theorem about the indicated prime form, not all weird numbers.

## The elementary small-excess branch

If \(E<q\), the abundance identity gives \(E<Mp\): indeed \(dq\ge q>M\). Since all quantities being multiplied are positive,
\[
E^2<Eq<Mpq.
\]

## Signed orbits in the remaining branch

Suppose \(E\ge q\). The previously proved general residue-orbit lemma supplies the integer parameters used below. Its derivation is reused unchanged in the new Lean file; only the final comparisons are new. Set \(h=\lfloor E/q\rfloor\ge1\).

For a positive signed step, there are integers \(t,\ell\ge1\) such that
\[
q>tp,\quad E<t(h+1)p,\quad h+2\le\ell+t,\quad
M\ge(t+1)(h\ell t+h+1).
\]
We claim \(M\ge t(h+1)^2\). If \(h\le t\), replace \(\ell\) by its lower bound one; the difference between the resulting lower bound and \(t(h+1)^2\) is
\[
ht(t-h)+h+1>0.
\]
If \(h\ge t\), the room inequality gives \(\ell\ge h-t+2\), hence
\[
\ell t-(h+1)\ge(t-1)(h-t+1)\ge0.
\]
Thus \(M\ge(t+1)(h+1)^2\), which also suffices. We obtain
\[
E^2<t^2(h+1)^2p^2\le Mtp^2<Mpq.
\]

For a negative signed step, the orbit derivation instead supplies \(t\ge2\) and
\[
q>(t-1)p,\qquad E<t(h+1)p.
\]
It therefore suffices to show
\[
M(t-1)\ge t^2(h+1)^2.
\]
There are two auxiliary-parameter cases.

In the positive auxiliary-parameter case,
\[
t\ge h+3,\qquad M\ge(t+1)(h(t+1)+1).
\]
The relevant difference is
\[
(t-1)(t+1)(h(t+1)+1)-t^2(h+1)^2
=ht^2(t-h-1)-h(t+1)-1>0,
\]
using \(h\ge1\) and \(t\ge h+3\ge4\).

In the nonpositive auxiliary-parameter case,
\[
M\ge2(ht)^2+3ht+3.
\]
Write the resulting difference as
\[
F(h,t)=h^2t^2(2t-3)+ht(t-3)-t^2+3t-3.
\]
For \(t\ge2\), \(F(1,t)=2t^3-3t^2-3\ge1\). Moreover
\[
F(h,t)-F(1,t)
=(h-1)\bigl((h+1)t^2(2t-3)+t(t-3)\bigr)\ge0.
\]
The expression in parentheses is at least \(2t^2-t>0\). Thus the needed inequality holds also at \(h=1,t=2\); no exceptional case is omitted. The formal proof uses the equivalent expansion in \(h-1\) and \(t-2\), whose coefficients are all positive.

In both negative cases,
\[
E^2<t^2(h+1)^2p^2\le M(t-1)p^2<Mpq,
\]
completing the proof.

## A certified actual example close to the coefficient two

The previously certified member of the dyadic family has
\[
n=748317383223732898679700898642448278997389958709248,
\quad E=38679427831177500409983536.
\]
Its exact arithmetic satisfies
\[
1999n<1000E^2<2000n.
\]
Thus \(1.999<E^2/n<2\), with numerical ratio approximately \(1.999282885695\). The verified `SquareRootExample.lean` reuses the Lucas primality certificates and primitive-weird theorem, proves the actual divisor sum explicitly, and states the ratio through that genuine excess. It leaves the main theorem's imports unchanged. This finite example does not establish the optimal asymptotic constant over actual weird numbers.

The general dyadic arithmetic family supplies the following sharpness argument in the relaxed model: for \(x\ge32\), its explicit polynomials give
\[
E^2\ge x^{10}-52x^9,\qquad
2n=x^3pq\le x^{10}+6x^9.
\]
The ratio therefore approaches one for \(E^2/(2n)\). The verified `SquareRootSharpness.lean` makes the needed lower-bound statement exact: given integers \(b>0\) and \(a<b\), choose \(m=58b+5\) and \(x=2^m\). The inequalities above imply
\[
a(M+1)pq<bE^2,\qquad aMpq<bE^2.
\]
Indeed \(x>58b\), and the cross-multiplied margin is bounded below by the positive quantity \(x^9(x-58b+6)\). The admissibility theorem certifies that these witnesses are block-free, have \(E\ge q\), and have the genuine dyadic core \(M=2^{3m}-1\). Consequently no rational coefficient below one can replace one in the arithmetic bound with denominator \(Mpq\), or with the larger denominator \((M+1)pq=2n\). This argument is arithmetic and asserts no infinitude of simultaneous prime pairs or asymptotic optimality over actual weird numbers.

## Search and provenance

The divisor-block setup is credited to Iannucci, [*On primitive weird numbers of the form* \(2^kpq\)](https://arxiv.org/pdf/1504.02761), Sections 2–3. Its stated abundance conjecture is the earlier one-third bound. Pajunen's [*On Primitive Weird Numbers*](https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf), Theorems 1–2, and the two AHMP papers ([2016](https://arxiv.org/pdf/1803.00324), [2019](https://arxiv.org/pdf/1802.07178)) were also compared. No explicit matching square-root theorem was located in those inspected texts.

Targeted web searches on 30 November included `"weird numbers" "abundance" "square root"`, `"weird numbers" "abundance" "sqrt"`, `"weird" "abundance" "n^{1/2}"`, `"primitive weird" "square-root bound"`, `"weird numbers" "abundance squared"`, `"weird numbers" "2n-pq"`, and `"Iannucci" "abundance" "square"`. The upstream PR query `weird "square root"` returned no records; the issue query `weird abundance` returned the earlier Iannucci submission and an unrelated Conway issue. No directly matching result was found. These searches do not prove absolute novelty, and the inaccessible-full-text limitations in the final novelty report still apply.

An independent exact integer scan checked 1,720,230,731 candidate tuples through \(M=1000\), including 648,891 block-free tuples in the \(E\ge q\) branch, without a counterexample. The scan is supporting evidence only. The theorem's justification is the unbounded argument above and its kernel-checked Lean proof.
