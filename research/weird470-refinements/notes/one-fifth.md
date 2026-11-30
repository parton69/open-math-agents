# A one-fifth abundance bound away from the Fermat-prime case

Let $n=2^k p q$ be weird, where $k\ge1$ and $p<q$ are odd primes. Write

$$M=2^{k+1}-1,\qquad E=\sigma(n)-2n.$$

**Theorem.** If $p\ne 2^{k+1}+1$, then

$$\boxed{5E<M(M+5).}$$

Equivalently,

$$\boxed{5(p-M)(q-M)>4M^2.}$$

Thus $E<M^2/5+M$ outside the indicated smaller-prime case. The previous Iannucci bound has leading coefficient $1/3$. The exception is of Fermat-prime type: primality of $2^{k+1}+1$ implies that $k+1$ is a power of two. In particular, the new bound applies automatically when $k+1$ is not a power of two.

## 1. Integer reduction

The divisor-block argument in Iannucci, and in the preceding formalized abundance proof, gives

$$p=M+d,\qquad 2\le d<M,\qquad d\text{ even},\qquad
E=M(p+1)-dq>0.$$

Moreover $E$ has no representation

$$E=a+bp+cq,\qquad 0\le a,b,c\le M,$$

with integer coefficients: such a representation would express the excess as a sum of distinct proper divisors, and complementation would express $n$ itself.

The added hypothesis $p\ne M+2$ gives $d\ge4$.

Set $h=\lfloor E/q\rfloor$. If $h=0$, then $E<q$ and

$$(d+1)E<M(M+d+1).$$

Since $d\ge4$, this implies $5E<M(M+5)$.

## 2. Bounded residue orbit

Suppose instead that $5E\ge M(M+5)$. Then $h\ge1$. The residues of $E-cq$ modulo $p$, for $0\le c\le h$, must all lie strictly between $M$ and $p$. Consequently their distances from $p$ have the form

$$e_c=e+cs,\qquad 1\le e_c\le d-1.$$

The step is constant because the possible differences lie in an interval shorter than $p$. The two useful congruences are

$$q\equiv s\pmod p,\qquad e\equiv d(s+1)\pmod p.$$

They exclude $s=0,1,-1$. The endpoint bounds give

$$h|s|\le d-2.$$

Since $p+1\le2M$, the assumed violation gives

$$E+dq=M(p+1)\le2M^2\le10E.$$

Hence $dq\le9E<9(h+1)q$, so

$$d<9(h+1).$$

If $h=1$, evenness gives $d\le16$ and therefore $|s|\le14$. If $h\ge2$, $|s|\ge15$ would give $15h\le d-2<9h+7$, impossible. Thus

$$2\le |s|\le14.$$

## 3. Finite parameter bounds

For a positive step, write $q=tp+s$, with $t\ge1$, and

$$e=d(s+1)-\ell p,\qquad \ell\ge1.$$

The remainder bounds $0\le E-hq<q$ imply

$$M=t(d+h)+\ell+r,\qquad 0\le r<t.$$

Putting $\alpha=s-\ell(t+1)$ gives

$$e=d(\alpha+1)-\ell(th+\ell+r),\qquad
 d\alpha+h(\ell+\alpha)<\ell(\ell+r).$$

The first formula implies $\alpha\ge0$, and the second then implies $h<\ell+r$. Therefore

$$\ell(t+1)\le14,\quad t\le13,\quad\ell\le7,\quad
\ell+t\le14,\quad h\le12,\quad r\le12,\quad d\le116.$$

For a negative step $s=-u$, write $q=tp-u$, with $t\ge2$, and

$$e=\ell p-d(u-1),\qquad 1\le\ell\le6.$$

The bound on $\ell$ follows from $2\ell<u\le14$. The remainder bounds give

$$M=t(d+h)-\ell+v,\qquad0\le v<t.$$

Put $\alpha=u-\ell(t+1)$. Then

$$e=d(1-\alpha)+\ell(th-\ell+v),$$

$$e-hu=d(1-\alpha)-h(\ell+\alpha)+\ell(v-\ell).$$

Whenever $th-\ell+v\ge0$, the inequality $e<d$ forces $\alpha\ge1$. If $t\ge14$, this applies and contradicts $u\le14$, since $u\ge\ell(t+1)+1\ge16$. Hence $t\le13$. If $h\ge13$, the same observation gives $\alpha\ge1$, and the second displayed identity makes $e-hu\le0$, a contradiction. Thus $h\le12$, $v\le12$, and $d\le116$ in this case too.

## 4. Exhaustion of the finite cases

The formal proof enumerates the bounded integer parameters, retaining the parity, endpoint and assumed abundance inequalities. No negative-step case survives. The positive-step cases have precisely the following possible configurations:

| $M$ | $d$ | $p$ | $q$ | $E$ | $h$ |
|---:|---:|---:|---:|---:|---:|
| 11 | 8 | 19 | 23 | 36 | 1 |
| 21 | 16 | 37 | 43 | 110 | 2 |
| 23 | 6 | 29 | 91 | 144 | 1 |
| 39 | 10 | 49 | 151 | 440 | 2 |
| 45 | 12 | 57 | 175 | 510 | 2 |
| 51 | 14 | 65 | 199 | 580 | 2 |
| 59 | 12 | 71 | 289 | 780 | 2 |

These are auxiliary integer configurations, without a primality assumption. None has $M+1$ a power of two. This contradicts $M=2^{k+1}-1$ and proves the theorem.

The source proves the slightly more general statement that any odd modulus $M$ outside the set $\{11,21,23,39,45,51,59\}$ has the one-fifth bound under the indicated block-free hypotheses and $d\ge4$.

## Formal artifact and scope

`ImprovedAbundance.lean` imports `IannucciBound.lean`. Its exported results are:

- `ImprovedAbundance.block_free_five_bound`: the general integer statement.
- `ImprovedAbundance.weird_abundance_nonfermat`: the full theorem using Mathlib's `Nat.Weird`.
- `ImprovedAbundance.weird_abundance_non_power_two_exponent`: the exponent-only corollary.

`lake build ImprovedAbundance` completed successfully under Lean 4.33.1, with the final module build taking 344 seconds in the shared research environment. `lake env lean AuditImproved.lean` also passed. The audit checks an explicit statement guard with `autoImplicit=false` and `relaxedAutoImplicit=false`; all three exported theorems and the guard depend only on `[propext, Classical.choice, Quot.sound]`.

SHA-256 of the verified `ImprovedAbundance.lean`:
`5cfd68ca3f146166ee8157d5d527515fa39d13cc925048c97d352a0d2c515838`.

The finite classification uses ordinary proof tactics checked by Lean's kernel. The independent integer script `check_improved_bound.py` reproduces the seven exceptional configurations; it is not part of the trusted proof.

The result gives a stricter necessary condition for weird numbers in the two-odd-prime family. It does not settle either open part of Erdős problem 470: existence of odd weird numbers or infinitude of primitive weird numbers. A targeted literature review did not locate this one-fifth refinement; independent prior-art review remains appropriate.

## References

D. E. Iannucci, *On Primitive Weird Numbers of the Form* $2^kpq$ (2015), Section 3, equation (6), https://arxiv.org/abs/1504.02761.

The preceding formalized Iannucci bound: https://github.com/lefttosolve2/open-math-agents/issues/149404.
