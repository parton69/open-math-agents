# A subquadratic abundance dichotomy

Let M,d,p,q,E be integers with M≥3, 2≤d<M, p=M+d, q>p,
E=M(p+1)−dq>0. Say these parameters are block-free when there is no
E=a+bp+cq with integers 0≤a,b,c≤M.

**Theorem.** If the parameters are block-free, either

1. E<q and (d+1)E<M(M+d+1), or
2. q≤E and E³<64M⁵.

The arithmetic statement requires neither parity nor primality. For an actual
weird number n=2^k p q, k≥1 and distinct odd primes p<q, take
M=2^(k+1)−1, d=p−M, E=σ(n)−2n. The earlier divisor-block bridge gives every
hypothesis, so the same dichotomy applies. In ordinary real notation, the
second alternative says E<64^(1/3) M^(5/3).

## Proof of the second alternative

Let h=floor(E/q)≥1. The earlier residue-orbit argument gives integers e,s with

- 0<e<d and 0<e+hs<d;
- p divides q−s and d(s+1)−e;
- 0≤E−hq<q;
- |s|≥2 and h|s|≤d−2.

This construction does not need a lower bound proportional to M² on E. Only
h≥1 is used. The constant-step argument works because d<M makes the possible
interval of consecutive residue differences shorter than p.

### Positive step

Write q=tp+s with t≥1, and d(s+1)=ℓp+e with ℓ≥1. The remainder condition
forces

M=t(d+h)+ℓ+r, 0≤r<t.

Set α=s−ℓ(t+1). From e>0 and e+hs<d one gets

α≥0, h<ℓ+r, s≥ℓ(t+1).

Consequently

M>td>hℓt², and h<ℓ+t.

Since h≤ℓ+t−2≤ℓt−1 and ℓ≥1, we have h≤ℓ²t. Therefore

(ht)³ ≤ h²ℓ²t⁴ = (hℓt²)² < M².

Also

E=(ht+r+1)p−e<t(h+1)p<4htM.

### Negative step

Write s=−u, q=tp−u with t≥2, and e=ℓp−d(u−1), ℓ≥1. Since p>2d and e<d,
2ℓ<u<d. The remainder condition gives

M=t(d+h)−ℓ+v, 0≤v<t,

and in particular td<2M. Set α=u−ℓ(t+1). Then

e=d(1−α)+ℓ(th−ℓ+v),
e−hu=d(1−α)−h(ℓ+α)+ℓ(v−ℓ).

If α≤0, the first identity and e<d give th<ℓ. Therefore

d>hu>2hℓ>2h²t,

and td<2M yields (ht)²<M. Hence (ht)³≤M².

If α≥1, the second identity and e−hu>0 give h<v−ℓ<t. In this case
M=t(d+h)−ℓ+v>td. Also u>t, so d>hu>ht. Thus ht²<M, and

(ht)³<h²t⁴<M².

In either case (ht)³≤M². As in the positive case,

E=(ht+v+1)p−e<t(h+1)p<4htM.

Cubing gives E³<64(ht)³M³≤64M⁵.

## Sharpness of the exponent for the arithmetic lemma

For integers t≥2, define

M=t³+t²+t, d=t²+1, p=M+d, q=tp+t+1, E=t²p−1.

These satisfy E=M(p+1)−dq and q≤E. They are block-free: if
E=a+bp+cq with a,b,c≥0 and a≤M, then E<tq forces c≤t−1. But

p | a+1+c(t+1),
0<a+1+c(t+1)≤M+t²=p−1,

which is impossible. As t grows, M~t³ and E~t⁵. More explicitly,
M≤2t³ and E≥t⁵ imply M⁵≤32E³. Thus a uniform exponent below 5/3 cannot
hold under only the arithmetic block-free hypotheses.

These are not asserted to be weird numbers. The parameters need not be prime,
and M+1=(t+1)(t²+1) is not a power of two for t>1. Sharpness is precisely
for the general arithmetic lemma.

## Consequences

The theorem gives the p-dependent bound

E < max(M+M²/(p−M+1), 64^(1/3)M^(5/3)).

For any fixed ε>0, a sequence with E≥εM² and M→∞ must eventually lie in
E<q, and its even offsets d=p−M are bounded. Hence positive normalized
abundance can only persist on finitely many prime forms
p=2^(k+1)+(d−1), with fixed even d.

This is a restriction on possible families; it does not establish the
infinitude of primitive weird numbers and says nothing directly about the
existence of odd weird numbers.

## Novelty audit (provisional)

The residue-orbit construction comes from the user's previously published
Iannucci-bound artifact (issue #149404). The unbounded-step growth analysis,
the dichotomy, and arithmetic sharpness family are developed in this session.
Targeted searches for weird abundance with exponent 5/3, subquadratic bounds,
and extensions of Iannucci's bound did not identify a matching statement.
This is a limited prior-art check, not an absolute novelty claim.
