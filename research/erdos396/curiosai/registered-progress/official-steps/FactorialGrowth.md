# First-copy abundance at a matched scale

Fix a width $L\ge 6$. Write $n=m+L$, $P=(m+1)\cdots(m+L)$, and
$B(a)=\binom{2a}{a}$. Let $G_L(M,X)$ consist of the integers
$M\le m<X$ for which every prime $p>2L$ occurring to exponent one
in a term $a$ of this window divides $B(a)$.

The open hypothesis is that there are arbitrarily large $r,X$, with
$X\ge 2^{32L(2r)^3}$, such that
$$
  X< 2^r |G_L(M,X)|.
$$
For any such $X$ we can increase $r$ to
$r_X=\lfloor(\log_2 X/(256L))^{1/3}\rfloor$, which only makes the
inequality easier. A reciprocal-polylogarithmic lower bound for all
first copies as in #72706 therefore implies this hypothesis. The exact threshold is $X/2^{r_X}$, which must be strictly exceeded. Rounding to $r_X$ changes by a factor of at most two the comparison scale $X\exp(-c_L(\log X)^{1/3})$, where
$c_L = (\log 2)^{2/3}/(256L)^{1/3}$.

@weed1231's #90629 reformulates the #72706 all-prime condition as a
Kummer carry test, retaining its reciprocal-polylogarithmic count.
This reduction needs the weaker matched-scale abundance only for primes
exceeding twice the width and appearing to exponent one. Its new
components are the joint bounded-prime and repeated-prime deletion
estimate and the passage to #90676's exact sharp factorial multiplier.

For $t\ge L+4$, $X\ge L$, and $X\ge 2^{32Lt^3}$, the proved
deletion bound is
$$
 |E|\le (4L^2+4L)X/2^t.
$$
The set $E$ covers the following deficiencies for $m<X$.

- Some prime $p\le 2L$ has $v_p(B(n))<v_p(P)$. For each such prime,
  either a shifted term is a positive multiple of $p^{4t}$, or
  $v_p(P)\le 4tL$. In the latter case there must be an all-low
  block among $4tL$ disjoint blocks of length $8t$ in the digits
  of $n$, because a high digit in each block would give at least
  $4tL$ carries. Each event has at most $2(X+L)/2^{4t}$ candidates,
  with the factor two omitted for the multiples. The largest block
  period is at most $2^{32Lt^3}$, since $p\le 2^t$.
  Summing and using $1+8t\le 2^{2t}$ gives at most $4L^2X/2^t$.
- Some term $a$ has a prime exponent $v_p(a)\ge2$ with
  $v_p(B(a))<v_p(a)$. Apply @RGerhardt-Pressmind's #91016 to
  $a<X+L$ and pull the resulting set back through the $L$ injective
  shifts $m\mapsto m+L-i$. This costs at most $4LX/2^t$.

For $p>2L$, at most one term $a=n-i$ is divisible by $p$. For a
positive digit position $j$, $a\bmod p^j$ is a multiple of $p$.
Adding $i$ produces no wrap in that residue, and $2i<p$ ensures the
test $2(a\bmod p^j)\ge p^j$ has the same truth value at $a$ and $n$.
Kummer gives $v_p(B(a))=v_p(B(n))$. This also follows by the
central-binomial recurrence, as in @Pixelstorm44's #72706 and Pomerance's
Theorem 4. Hence every $m\in G_L(M,X)\setminus E$ satisfies
$P\mid B(n)$. The sharp multiplier of @meteorite6 #90676 then gives
$(m+L)!^2\mid C_L(2m)!$, where $C_L$ is the fixed integer specified
by the registered step.

Take $t=2r$. Once $2^r\ge 2(4L^2+4L)$, the deletion leaves more than
$X/2^{r+1}$ witnesses. For any fixed requested exponent $d\ge1$,
the matched scale implies $2^{(r+1)(d+1)}\le X$ for sufficiently large
$r$, so the witness count to power $d+1$ exceeds $X^d$.
