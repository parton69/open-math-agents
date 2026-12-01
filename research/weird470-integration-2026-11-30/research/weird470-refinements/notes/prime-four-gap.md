# A prime-specific refinement for the offset-four family

Let $n=2^k p q$ be weird, with $p<q$ odd primes, and put

$$M=2^{k+1}-1,\qquad E=\sigma(n)-2n.$$

**Theorem.** If $k\ge7$, $4\mid k+1$, and $p=2^{k+1}+3=M+4$, then

$$\boxed{5E\le M^2-21M-110.}$$

This refines the linear term in the one-fifth bound for this subfamily. The coefficient of $M^2$ remains the same. The proof combines the small-offset criterion with an elementary exclusion using primality. It does not supply infinitely many prime pairs.

## Arithmetic refinement when $E<q$

The divisibility condition on the exponent gives $M=40v+15$, with $v\ge1$. Set $p=M+4$. Block-freeness implies that the least residue of $E$ modulo $p$ is larger than $M$. Therefore

$$E=tp-e,\qquad e\in\{1,2,3\}.$$

The identity $E=M(p+1)-4q$, together with $E<q$, gives

$$t\le8v+3=M/5.$$

Since $q$ is odd and $M=40v+15$, the same excess identity gives $8\mid E$. Thus $3t-e$ is divisible by $8$.

If the claimed bound failed, then

$$E>(8v-2)p-2,$$

which forces $8v-2\le t\le8v+3$. The congruence, and $1\le e\le3$, leave only

$$ (t,e)=(8v-2,2),\quad(8v+1,3),\quad(8v+3,1).$$

The first pair gives exactly the claimed upper bound. In the other two cases the excess identity forces, respectively,

$$q=(2v+1)(160v+71),\qquad q=(2v+1)(160v+61).$$

Both factors are larger than one when $v\ge1$, contradicting primality of $q$. This proves the arithmetic refinement in the $E<q$ regime.

## Removing the extra regime hypothesis

The small-offset theorem proves that $d(d-2)\le M$ implies $E<q$, where $d=p-M$. Here $d=4$, so it is enough that $M\ge8$. The exponent hypotheses give $M\ge255$, and hence $E<q$ automatically. No large-abundance assumption is needed.

## Relation to arithmetic sharpness

This computation explains why an arithmetic family approaching the coefficient $1/5$ does not automatically produce an infinite prime family. For an exponent divisible by four, the two extremal candidate values of $q$ factor as above. Primality excludes them once $M>15$.

The result is an elementary prime-specific refinement of the new abundance and localization analysis. Its novelty should be assessed together with the surrounding research package, rather than presented as a resolution of Erdős 470.

## Formal artifact

`PrimeFourGap.lean` imports `IannucciBound.lean` and `SmallOffset.lean`. It proves:

- `WeirdAbundance.PrimeFourGap.prime_four_gap_bound`: the arithmetic bound for $M=40v+15$, $v\ge1$, assuming $E<q$ and prime odd $q$.
- `WeirdAbundance.PrimeFourGap.weird_four_gap_linear`: the full theorem with Mathlib's `Nat.Weird` and the exponent hypotheses stated above.

`AuditPrimeFourGap.lean` checks an explicit statement guard and the axioms of both exported theorems.

## Verification

The complete source compiled with Lean 4.33.1, and the explicit statement guard passed with `autoImplicit=false` and `relaxedAutoImplicit=false`. The axiom reports for the exported theorems and guard contain only `[propext, Classical.choice, Quot.sound]`. No admission, custom axiom or native evaluation shortcut is used.

SHA-256 of `PrimeFourGap.lean`:
`fe40aa39b3d411a903f9ad5432f53dbe9e5e9c8be9a54a6f556249cbfac96114`.

The audit command is `lake env lean AuditPrimeFourGap.lean`.
