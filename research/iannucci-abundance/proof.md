# The abundance bound for weird numbers of the form $2^k p q$

## Statement

Write $\sigma(n)$ for the sum of the positive divisors of $n$. A positive integer $n$ is **weird** if $\sigma(n)>2n$ and $n$ cannot be expressed as a sum of distinct proper divisors.

Let $k\ge 1$, let $p<q$ be distinct odd primes, and suppose that

$$
n=2^k p q
$$

is weird. Put

$$
M=2^{k+1}-1,
\qquad
E=\sigma(n)-2n.
$$

In Section 3, equation (6), of *On Primitive Weird Numbers of the Form $2^k p q$*, Iannucci conjectured

$$
M<E<\frac{(M+1)(M+2)}{3}.
$$

The lower bound is the binary-divisor observation established in that paper. We prove the conjectured **upper bound**.

**Theorem.** Under the hypotheses above,

$$
\boxed{\;3E<(M+1)(M+2).\;}
$$

The proof reduces the question to an integer residue calculation. An assumed violation forces a residue sequence to have a constant signed step with absolute value at most six. Negative steps are excluded algebraically; positive steps reduce to eleven explicitly listed integer configurations. The complete argument, including the passage from weird numbers to the integer calculation, is verified in the accompanying [Lean source](IannucciBound.lean).

## 1. Reduction to an integer statement

Multiplicativity of the divisor sum gives

$$
\begin{aligned}
E
&=M(p+1)(q+1)-(M+1)pq\\
&=M(p+q+1)-pq.
\end{aligned}
\tag{1}
$$

First, $p>M$. Otherwise, write $p$ as a sum of distinct powers of two with exponents at most $k$. Multiplying that sum by $q$, and adjoining the divisors

$$
pq,\;2pq,\;\ldots,\;2^{k-1}pq,
$$

represents

$$
pq+(2^k-1)pq=n
$$

as a sum of distinct proper divisors of $n$. The two sets of divisors are disjoint because $p$ is an odd prime. This contradicts weirdness.

Set $d=p-M$. Since $p$ and $M$ are odd, $d$ is even and $d\ge 2$. Equation (1) becomes

$$
E=M(p+1)-dq>0.
\tag{2}
$$

As $q\ge p+1$, the inequality $d\ge M$ would imply

$$
E\le (M-d)(p+1)\le 0.
$$

Consequently,

$$
2\le d<M,
\qquad
p=M+d.
\tag{3}
$$

Every integer in $[0,M]$ is a sum of distinct powers $2^i$ with $0\le i\le k$. Therefore, a representation

$$
E=a+bp+cq,
\qquad
0\le a,b,c\le M,
\tag{4}
$$

would express $E$ as a sum of distinct proper divisors of $n$, using the three disjoint blocks

$$
\{2^i:0\le i\le k\},
\qquad
\{2^i p:0\le i\le k\},
\qquad
\{2^i q:0\le i\le k\}.
$$

The sum of all proper divisors of $n$ is $n+E$. Taking the complement of the chosen divisors would express $n$ as a sum of distinct proper divisors. Thus (4) is impossible. The same complement argument, applied only to the first block, gives the known lower bound $E>M$.

It remains to prove the following arithmetic lemma.

**Lemma.** Let $M,d,p,q,E$ be integers such that $M\ge 3$ is odd, $d$ is even,

$$
2\le d<M,
\qquad
p=M+d,
\qquad
q>p,
\qquad
E=M(p+1)-dq>0.
$$

If there are no integers $a,b,c$ satisfying (4), then

$$
3E<M(M+3).
\tag{5}
$$

No primality hypothesis is needed in this lemma. Its conclusion implies the theorem because

$$
M(M+3)<(M+1)(M+2).
$$

## 2. A short interval of residues

For the rest of the proof, assume the hypotheses of the lemma. Let

$$
h=\left\lfloor\frac{E}{q}\right\rfloor.
$$

We have $E<Mp$, since $dq>M$, and $h<M$, since

$$
\frac{E}{q}
=\frac{M(p+1)}{q}-d
<M+1-d
\le M-1.
$$

For $0\le c\le h$, let $R_c$ be the least nonnegative residue of $E-cq$ modulo $p$. If $R_c\le M$, then

$$
E
=R_c+\left\lfloor\frac{E-cq}{p}\right\rfloor p+cq
$$

would be a representation of the forbidden form (4). Its coefficients are nonnegative and at most $M$: indeed, $0\le E-cq\le E<Mp$ and $c\le h<M$. Hence

$$
M<R_c<p.
$$

Define $e_c=p-R_c$. Then

$$
1\le e_c\le d-1
\qquad(0\le c\le h).
\tag{6}
$$

If $h=0$, then $E<q$. Combining this with $E+dq=M(p+1)$ yields

$$
E
<\frac{M(M+d+1)}{d+1}
=M+\frac{M^2}{d+1}
\le M+\frac{M^2}{3}.
$$

This proves (5) in that case. We may assume $h\ge 1$ and, seeking a contradiction, suppose that

$$
3E\ge M(M+3).
\tag{7}
$$

### 2.1. The signed step is constant

Each difference $e_{c+1}-e_c$ is congruent to $q$ modulo $p$ and lies in the interval $[2-d,d-2]$. This interval has length $2d-4<p$, because $d<M$. All these differences must therefore be the same integer $s$.

Writing $e=e_0$, we obtain

$$
e_c=e+cs,
\qquad
1\le e,\;e+hs\le d-1,
\qquad
h|s|\le d-2.
\tag{8}
$$

Moreover,

$$
e\equiv d(s+1)\pmod p.
\tag{9}
$$

Indeed, $e\equiv-E\pmod p$, equation (2) gives $E\equiv-d(q+1)\pmod p$, and $q\equiv s\pmod p$.

The values $s=0,-1,1$ are impossible. For $s=0$ and $s=1$, respectively, the integer $d(s+1)-e$ is strictly between $0$ and $p$. For $s=-1$, it is $-e$, strictly between $-p$ and $0$. None of these integers is divisible by $p$, contradicting (9). Thus $|s|\ge 2$.

### 2.2. The signed step has absolute value at most six

Since $p+1\le 2M$, equations (2) and (7) give

$$
E+dq=M(p+1)\le 2M^2\le 6E.
$$

It follows that

$$
dq\le 5E<5(h+1)q,
\qquad\text{so}\qquad
d<5(h+1).
\tag{10}
$$

If $h=1$, then (10) and the evenness of $d$ imply $d\le 8$, whence $|s|\le 6$ by (8). If $h\ge 2$ and $|s|\ge 7$, then

$$
7h\le d-2<5h+3,
$$

which is impossible. We have reduced the argument to

$$
s\in\{-6,-5,-4,-3,-2,2,3,4,5,6\}.
\tag{11}
$$

## 3. Excluding negative steps

Suppose $s=-u$, where $2\le u\le 6$. Since $q>p$ and $u<d<p$, write

$$
q=tp-u,
\qquad
t\ge 2.
$$

By (9), there is an integer $\ell$ such that

$$
e=\ell p-d(u-1),
\qquad
1\le e\le d-1.
$$

Therefore

$$
d(u-1)<\ell p<du.
$$

These inequalities give $\ell\ge 1$ and $2\ell<u$, since $p>2d$. In particular, $\ell\le 2$.

The abundance identity is now

$$
E=(M-dt+1+\ell)p-e.
$$

Put $j=M-t(d+h)+1+\ell$. By the definition of $h$ and (8),

$$
0\le E-hq=jp-(e-hu)<q,
\qquad
1\le e-hu\le d-1.
$$

These inequalities force $1\le j\le t$. Indeed, $j\le 0$ makes the remainder negative, while $j\ge t+1$ makes it larger than $tp>q$. With $v=j-1$, we have $0\le v<t$ and

$$
M=t(d+h)-\ell+v.
$$

Set $\alpha=u-\ell(t+1)$. Substitution gives

$$
\begin{aligned}
e&=d(1-\alpha)+\ell(th-\ell+v),\\
e-hu&=d(1-\alpha)-h(\ell+\alpha)+\ell(v-\ell).
\end{aligned}
$$

Since $e<d$,

$$
d\alpha>\ell(th-\ell+v)\ge 0.
$$

The last inequality follows from $t\ge 2$, $h\ge 1$, $\ell\le 2$ and $v\ge 0$. Hence $\alpha\ge 1$, so

$$
\ell(t+1)\le u-1\le 5.
$$

This forces $\ell=1$ and $t\le 4$. But then

$$
e-hu
=d(1-\alpha)-h(1+\alpha)+v-1
\le -2+(t-1)-1
=t-4
\le 0,
$$

contradicting (8).

## 4. Positive steps

Suppose $2\le s\le 6$. Write

$$
q=tp+s,
\qquad
t\ge 1.
$$

Equation (9) gives

$$
e=d(s+1)-\ell p,
\qquad
\ell\ge 1.
$$

The remainder identity is

$$
E-hq=(M-t(d+h)+1-\ell)p-(e+hs).
$$

Its coefficient of $p$ lies between $1$ and $t$. For the upper bound, a coefficient at least $t+1$ would make the remainder larger than $tp+M>tp+s=q$. Thus

$$
M=t(d+h)+\ell+r,
\qquad
0\le r<t.
\tag{12}
$$

Set $\alpha=s-\ell(t+1)$. We obtain

$$
e=d(\alpha+1)-\ell(th+\ell+r)
\tag{13}
$$

and, using $e+hs<d$,

$$
d\alpha+h(\ell+\alpha)<\ell(\ell+r).
\tag{14}
$$

Equation (13) and $e>0$ imply $\alpha\ge 0$, so $\ell(t+1)\le 6$.

In fact, $\alpha=0$. If $\alpha\ge 1$, then $\ell(t+1)\le 5$. For $\ell=1$, this gives $t\le 4$, while the left side of (14) is at least $2+2=4$ and its right side is $1+r\le t\le 4$, a contradiction. For $\ell=2$, we must have $t=1$ and $r=0$; the left side of (14) is at least $2+3=5$ and the right side is $4$. The case $\ell\ge 3$ is excluded by $\ell(t+1)\le 5$.

Consequently,

$$
s=\ell(t+1),
\qquad
e=d-\ell(th+\ell+r)>0,
\qquad
h<\ell+r.
\tag{15}
$$

Together with $t,\ell\ge 1$ and $r<t$, these conditions give

$$
t\le 5,
\qquad
\ell\le 3,
\qquad
\ell+t\le 6,
\qquad
h\le 4.
$$

Equation (10) then yields $d\le 24$.

### 4.1. The remaining configurations

We now impose (10), (12), (15), the evenness of $d$, and the oddness of $M$. The complete list of possibilities is below. In each row,

$$
p=M+d,
\qquad
q=tp+s,
\qquad
E=M(p+1)-dq.
$$

These are auxiliary integer configurations; the table is not a list of weird numbers.

| $M$ | $d$ | $h$ | $t$ | $\ell$ | $r$ | $s$ | $E$ | $M^2-3E$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 8 | 1 | 1 | 2 | 0 | 4 | 36 | 13 |
| 23 | 6 | 1 | 3 | 1 | 1 | 4 | 144 | 97 |
| 29 | 8 | 1 | 3 | 1 | 1 | 4 | 182 | 295 |
| 39 | 8 | 1 | 4 | 1 | 2 | 5 | 328 | 537 |
| 39 | 10 | 2 | 3 | 1 | 2 | 4 | 440 | 201 |
| 45 | 12 | 2 | 3 | 1 | 2 | 4 | 510 | 495 |
| 47 | 8 | 1 | 5 | 1 | 1 | 6 | 384 | 1057 |
| 51 | 14 | 2 | 3 | 1 | 2 | 4 | 580 | 861 |
| 59 | 12 | 2 | 4 | 1 | 2 | 5 | 780 | 1141 |
| 67 | 14 | 2 | 4 | 1 | 2 | 5 | 888 | 1825 |
| 83 | 14 | 2 | 5 | 1 | 2 | 6 | 1260 | 3109 |

Every row has $3E<M^2$, contradicting (7).

### 4.2. Exhaustiveness of the table

The table can be checked directly from (15), without a search over primes or large integers.

**Case $\ell=1$.** We have $s=t+1$, $r\ge h$, and $t\le 5$. The parity condition in (12), since $d$ is even and $M$ is odd, is

$$
th+r\equiv 0\pmod 2.
$$

The other conditions are

$$
d>th+1+r,
\qquad
d<5(h+1).
$$

For $h=1$, the possibilities surviving these inequalities and parity are

$$
\begin{array}{c|c}
(t,r)&d\\ \hline
(3,1)&6,8\\
(4,2)&8\\
(5,1)&8
\end{array}
$$

For $h=2$, they are

$$
\begin{array}{c|c}
(t,r)&d\\ \hline
(3,2)&10,12,14\\
(4,2)&12,14\\
(5,2)&14.
\end{array}
$$

For $h=3$, we need $t\ge 4$. The choice $(t,r)=(4,3)$ fails parity; the only parity-compatible choice for $t=5$ is $r=3$, which would require $d>19$ and $d<20$. For $h=4$, we must have $(t,r)=(5,4)$, requiring $d>25$ and $d<25$. Thus neither $h=3$ nor $h=4$ contributes a row.

**Case $\ell=2$.** The inequality $\ell(t+1)\le 6$ gives $t\le 2$. If $t=1$, then $r=0$ and $h=1$; the conditions $d>6$, $d<10$ and $d$ even give $d=8$. If $t=2$, oddness of $M$ forces $r=1$, and $h<3$. The condition $e>0$ requires

$$
d>4h+6.
$$

For $h=1$ this contradicts $d<10$; for $h=2$ it requires an even integer strictly between $14$ and $15$. No additional row occurs.

**Case $\ell=3$.** Necessarily $t=1$, $r=0$, and $h\le 2$. The condition $e>0$ gives $d>3h+9$, which is incompatible with $d<5(h+1)$ for $h=1,2$.

This proves that the eleven rows are exhaustive, completes the arithmetic lemma, and proves the theorem.

## 5. Consequence for a search by factorization

Equation (1) is equivalent to

$$
(p-M)(q-M)=M(M+1)-E.
$$

The proved upper bound therefore gives the necessary condition

$$
\boxed{\;3(p-M)(q-M)>2(M^2-1).\;}
$$

This excludes part of the range of factor pairs when searching for weird numbers of the form $2^k p q$. It is a necessary condition, not a construction of prime pairs or a sufficient condition for weirdness.

The theorem does not establish the infinitude of primitive weird numbers or the existence of odd weird numbers. It settles the abundance bound for the specified family.

**Remark on the arithmetic bound.** The intermediate inequality $3E<M(M+3)$ has a smaller right side than Iannucci's by two. For the present family, however, $M\equiv 3\pmod 4$, $M\equiv 0$ or $1\pmod 3$, and $4\mid E$. These congruences make the two strict inequalities equivalent for the admissible integral values of $E$. We use the intermediate bound in the proof and state the result in Iannucci's original form.

## 6. Formal verification

The complete theorem is exported by [IannucciBound.lean](IannucciBound.lean) as

```lean
WeirdAbundance.iannucci_weird_abundance
```

Its hypotheses require $k\ge 1$, distinct odd primes $p<q$, and `Nat.Weird` for $2^k p q$. Its conclusion is

$$
3\bigl(\sigma(2^k p q)-2\cdot 2^k p q\bigr)
<2^{k+1}\bigl(2^{k+1}+1\bigr),
$$

which is exactly the stated upper bound after substituting $M=2^{k+1}-1$. The final divisor sum and subtraction are taken in the integers, so the statement does not use truncated subtraction.

The source was checked with **Lean 4.33.1** and mathlib commit

```text
0df444a360eaa60ab8c11dca51a86af692955474
```

The axiom audit of the complete exported theorem reports only

```text
[propext, Classical.choice, Quot.sound]
```

The proof uses no `sorry`, `sorryAx`, `native_decide`, or custom axiom. The finite arithmetic cases are proved by ordinary Lean tactics and checked by the kernel. See the [audit declarations](Audit.lean) and [reproduction instructions](README.md).

## Reference

D. E. Iannucci, *On Primitive Weird Numbers of the Form $2^k p q$* (2015), Section 3, equation (6). [arXiv:1504.02761](https://arxiv.org/abs/1504.02761); [preprint PDF](https://arxiv.org/pdf/1504.02761); [published PDF](https://www.iosrjournals.org/iosr-jm/papers/Vol11-issue3/Version-3/K0113386130.pdf). DOI: [10.9790/5728-113386130](https://doi.org/10.9790/5728-113386130).
