# A square-root window forcing the one-block regime

Let $n=2^k p q$ be weird, where $k\ge1$ and $p<q$ are odd primes. Set

$$M=2^{k+1}-1,\quad d=p-M,\quad E=\sigma(n)-2n.$$

**Theorem.** If $d(d-2)\le M$, then

$$\boxed{E<q,\qquad(d+1)E<M(M+d+1).}$$

The condition has the equivalent form

$$\boxed{(p-2^{k+1})^2\le2^{k+1}.}$$

Thus, when the smaller prime lies within this square-root window above $2^{k+1}$, the excess is always smaller than the larger prime. A search in this region can use the single-residue criterion for the excess instead of testing several $q$-translated blocks.

Conversely, a block-free excess in the regime $E\ge q$ must satisfy $M<d(d-2)$. The theorem applies to the integer block-free model without primality or parity assumptions on its variables, provided the standard hypotheses $M\ge3$, $2\le d<M$, $p=M+d<q$ and $E=M(p+1)-dq>0$ hold.

## Proof

Assume $E\ge q$. The constant residue orbit from `GeneralAbundance.lean` supplies integers $h,s,e$ with

$$h\ge1,\qquad 2\le|s|,\qquad h|s|\le d-2,\qquad0<e<d,$$

and

$$p\mid x,\qquad x=d(s+1)-e.$$

In particular, $|s|\le d-2$. The assumed small-offset inequality gives

$$d(d-1)\le M+d=p.$$

If $s\ge2$, then

$$0<x=d(s+1)-e<d(d-1)\le p.$$

If $s\le-2$, then

$$0<-x=e+d(-s-1)<d(d-2)<d(d-1)\le p.$$

Either case contradicts the divisibility of the nonzero integer $x$ by $p$. Hence $E<q$. The abundance identity immediately yields

$$(d+1)E=E+dE<E+dq=M(p+1)=M(M+d+1).$$

## Formal artifact

`SmallOffset.lean` imports `GeneralAbundance.lean` and proves:

- `WeirdAbundance.SmallOffset.block_free_small_offset`: the general integer theorem, including both conclusions.
- `WeirdAbundance.SmallOffset.weird_arithmetic_data`: a reusable verified bridge from Mathlib's `Nat.Weird` to the integer model.
- `WeirdAbundance.SmallOffset.weird_small_offset`: the full weird-number theorem.

`AuditSmallOffset.lean` checks an explicit statement guard and the axioms of all three results.

The residue orbit and the divisor/subset-sum setup are credited to the preceding abundance work. The small-offset exclusion is the additional argument here. It supplies a search restriction and a family-dependent abundance bound, not a resolution of either open part of Erdős problem 470.

## Verification

The complete source compiled with Lean 4.33.1, and the explicit statement guard passed with `autoImplicit=false` and `relaxedAutoImplicit=false`. The axiom reports for the exported theorems and guard contain only `[propext, Classical.choice, Quot.sound]`. No admission, custom axiom or native evaluation shortcut is used.

SHA-256 of `SmallOffset.lean`:
`f479ef8358b6a106121ca254d997dd046739c9e496c818628fb3f517e3097e6b`.

The audit command is `lake env lean AuditSmallOffset.lean`.
