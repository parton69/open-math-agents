# A constructive positive-residue family

Let k≥1 and M=2^(k+1)−1. Choose integers t,r,d with

1≤r<t, M=t(d+r)+r+1, and d>(t+1)r+1.

Define p=M+d and q=tp+t+1. **If p and q are prime, then 2^k p q is a
primitive weird number.** Its abundance is at least q, and hence this family
lies in the second branch of the subquadratic dichotomy.

This is a construction conditional on the primality of two explicitly given
integers. No assertion that infinitely many parameter choices pass the
primality conditions is made.

## Selecting the parameters

For a chosen t, set r=(M−1) mod t and d=floor((M−1)/t)−r. The displayed
identity for M then holds automatically. Retain the parameters only when
r≥1 and d>(t+1)r+1, and test the two candidate factors for primality.

This is a small explicit part of the positive-step parameterization, not a
complete classification of weird numbers or of the E≥q regime.

## Proof

Put e=d−(t+1)r−1>0 and A=(t+1)r+1. The abundance identity is

E=M(p+1)−dq=Ap−e.

Moreover e+r(t+1)=d−1. The hypotheses imply

q≤E<(r+1)q.

If E=a+bp+cq with a,b,c≥0 and a≤M, then E<(r+1)q implies c≤r. Since
q=tp+(t+1) and E+e=Ap,

p | a+e+c(t+1),
0<a+e+c(t+1)≤M+e+r(t+1)=p−1,

which is impossible. Thus E is block-free.

To pass from block-freeness to weirdness, complement a hypothetical
semiperfect divisor subset inside the proper divisors. Its complement sums
to E. Partition those divisors according to divisibility by p and q. This
writes E=a+pb+qc with 0≤a≤M. The elementary inequalities E<Mp and E<Mq
force 0≤b,c≤M, contradicting block-freeness.

Finally p,q>2^(k+1). Every proper divisor of 2^k p q is deficient, by its
factorization 2^i p^ε q^δ and the geometric sum for powers of two. Hence the
result is primitive weird.

The general divisor decomposition and primitivity proof adapt already
accepted OMA proofs, with attribution to biondadave and ivillar. The residue
parameter construction is derived here from the new orbit analysis. The
formal theorem uses Mathlib's actual Nat.Weird and spells out that no proper
divisor is weird; it does not rely on an opaque replacement definition.

## Verified examples

The case k=7,t=9,r=2,d=26 gives p=281,q=2539 and E=5896≥q. Both factors and
the complete primitive-weird statement are certified by the Lean kernel.
This number is already known and is not presented as a record.

Additional concrete certificate checks cover k=8,p=569,q=4561,E=26732;
and the k=15 examples p=65537,q=1433916791,E=1427199248 and
p=65539,q=862050851,E=846960496. These illustrate the different abundance
regimes. Their certificate proofs do not perform a full subset-sum search.

## What the sharpness examples do not imply

The separate 5/3 sharpness family in GeneralAbundance has non-dyadic M and is
only an example for the arithmetic lemma. The tempting dyadic 1/5 family
with p=M+4 and q=(M/5)p+(M+1)/4, when k+1 is a multiple of four, is also
only an arithmetic sharpness example. If T=2^(k−1), its q factors as
(T+1)(16T−3)/5. Because 5 divides T+1, q is composite beyond the smallest
case. That family cannot give infinitely many actual weird numbers.
