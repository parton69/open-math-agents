# Optimal constant in the unrestricted arithmetic model

**Status, 30 November 2026:** the complete theorem below is now formalized and kernel checked. `OptimalNegative.lean` proves the constant-one negative branch; `OptimalPositive.lean` proves the sharp positive branch using the integer comparisons in `OptimalMonotonicity.lean`; `SharpModelMaximum.lean` proves the exact family maximum. `OptimalAbundance.lean` combines the branches, bridges to actual `Nat.Weird`, verifies attainment, and proves the consequent uniform-coefficient lower bound. Independent expanded-statement guards and axiom audits passed with only `propext`, `Classical.choice`, and `Quot.sound`. The hand proof below was independently reviewed, including exact symbolic identity checks. Its derivative explanations are replaced by polynomial certificates in Lean. The arithmetic model does not impose primality or require `M+1` to be a power of two.

## Proved sharp theorem

Suppose integers satisfy

\[
3\le M,\qquad 2\le d<M,\qquad p=M+d<q,
\qquad E=M(p+1)-dq\ge q,
\]

and `BlockFree M p q E`: there are no integers `0<=a,b,c<=M` with `E=a+bp+cq`.
Then the sharp universal bound is

\[
\boxed{368484741360099\,E^3\le
388697347592000\,M^5.}
\]

Equality is attained at

\[
(M,d,p,q,E)=(819,82,901,8119,72980).
\]

Thus the least constant in `E^3<=C M^5` for this unrestricted arithmetic class is

\[
C_*={388697347592000\over368484741360099}
=1.0548533058853267\ldots.
\]

This equality tuple is not a weird number of the required prime form: `M+1=820` is not a power of two, and `p=901` is composite. Consequently optimality for the arithmetic relaxation must not be advertised as optimality for actual weird numbers.

## Orbit data already proved in GeneralAbundance

The existing formal orbit decomposition reduces every tuple to one of two signs. All the auxiliary quantities here are integers.

For a positive orbit it gives

\[
h,t,l\ge1,\quad0\le r<t,\quad h<l+r,
\quad M=t(d+h)+l+r,
\]

\[
a\ge0,\quad s=l(t+1)+a,\quad
e=d(a+1)-l(th+l+r),
\]

\[
0<e<d,\quad e+hs<d,
\quad da+h(l+a)<l(l+r),
\]

and

\[
E=(ht+r+1)p-e.
\]

For a negative orbit it gives

\[
h,l\ge1,\quad t\ge2,\quad0\le v<t,
\quad M=t(d+h)-l+v,
\]

\[
u=l(t+1)+a,\quad
e=d(1-a)+l(th-l+v),
\]

\[
2l<u,\qquad0<hu<e<d,
\qquad E=(ht+v+1)p-e.
\]

In the negative case `a>=1`, one additionally has

\[
h(l+a)<l(v-l),\qquad td<M.
\]

All this comes from the existing integer proof; no new analytic assumption is introduced below.

## Positive orbits with l>=2 have E^3<M^5

Put `A=(h+1)(t+1)` and `D=hlt+h+1`. The orbit inequalities imply

\[
E<t(h+1)p<AM,
\]

because `td<M`, and

\[
d\ge hl(t+1)+1,\qquad l+r\ge h+1,
\]

so

\[
M\ge(t+1)(hlt+h+1)=(t+1)D.
\]

If `t<=h`, then `l>=h-t+2` and

\[
lt-(h+1)\ge(t-1)(h-t+1)\ge0.
\]

Consequently `D>=(h+1)^2` and `A^3<=M^2`.

If `h<=t` and `l>=2`, then

\[
D-(h+1)(t+1)=(h(l-1)-1)t\ge0.
\]

Again `A^3<=M^2`, now using `h+1<=t+1`. In either case `E<AM` gives `E^3<M^5`.

## Positive l=1 reduces exactly to the one-parameter family

Here `1<=h<=r<=t-1`, hence `t>=2`. The inequality

\[
da+h(1+a)<1+r\le t
\]

and `d>hs>=s>=t+1` force `a=0`.

Let `B=ht+r+1`. Then

\[
t+2\le B\le t^2,\quad e=d-B>0,\quad d\ge B+1,
\]

\[
M=td+B,\qquad
E=((t+1)B-1)d+B^2+B.
\]

For fixed `t,B`, write `A_0=(t+1)B-1` and `C_0=B^2+B`. The derivative of `E^3/M^5` with respect to the real variable `d` has the sign of

\[
3A_0M-5tE
=-2tA_0d+B((3-2t)B-3-5t)<0.
\]

Thus replacing `d` by its least permitted value `B+1` can only increase the ratio. At this endpoint,

\[
M_0=(t+1)B+t,\qquad
E_0=(t+2)B^2+(t+1)B-1.
\]

The derivative of `E_0^3/M_0^5` with respect to `B` has the sign of

\[
(t+1)(t+2)B^2+(4t^2+8t-2)B+(t+1)(3t+5)>0.
\]

Therefore replacing `B` by `t^2` can only increase the ratio. Equality throughout forces

\[
h=r=t-1,\quad d=t^2+1,
\quad M=t^3+t^2+t,
\]

\[
p=M+t^2+1,\quad q=tp+t+1,
\quad E=t^2p-1=t^5+2t^4+t^3+t^2-1.
\]

This is precisely the family already proved block-free by `WeirdAbundance.General.sharp_family_block_free`; its abundance identity is `sharp_family_identity`.

The intermediate monotonic replacements only enlarge a numerical upper bound; they need not preserve every orbit admissibility condition. Attainment is established separately by the formally verified block-free family.

The derivative arguments above are ordinary real-calculus proofs of monotonicity on positive intervals. The completed Lean implementation in `OptimalPositive.lean` and its monotonicity helpers instead uses polynomial cross-multiplication; no calculus assumption enters the formal theorem.

In particular, the second monotonicity has a short calculus-free replacement. For `B2>=B1>0`,

\[
\begin{aligned}
&E_0(B_2)M_0(B_1)^2-E_0(B_1)M_0(B_2)^2\\
&=(B_2-B_1)\bigl[(t+1)(t^2+2t-1)B_1B_2\\
&\qquad+((t+2)t^2+(t+1)^2)(B_1+B_2)
 +(t+1)t(t+2)\bigr]\ge0.
\end{aligned}
\]

Thus `E0(B)/M0(B)^2` increases, as does `M0(B)`; their product
`[E0(B)/M0(B)^2]^3*M0(B)=E0(B)^3/M0(B)^5` increases.

## Every negative orbit has E^3<M^5

### Negative a>=1

First strengthen the existing bound to `t>=h+4`.

If `l>=2`, the existing `t>=h+l+2` suffices. If `l=1`, then

\[
h(1+a)<v-1
\]

with `a>=1` gives `v>=2h+2` and `t>=2h+3>=h+4`.

The orbit inequalities give

\[
E<(h+1)(t+1)M,
\qquad M\ge(t+1)(h(t+1)+1).
\]

For completeness, the latter follows from `u>=t+2`, `d>=hu+2`, and `v-l>=h+1` in the identity for `M`; it is a weaker bound than direct substitution yields.

Set `w=h-1>=0` and `z=t-h-4>=0`. The exact identity

\[
\begin{aligned}
&[h(t+1)+1]^2-(h+1)^3(t+1)\\
&=w^3z+2w^3+w^2z^2+10w^2z+15w^2\\
&\quad+2wz^2+16wz+18w+z^2+6z+1
>0
\end{aligned}
\]

proves `[(h+1)(t+1)]^3<M^2`, and therefore `E^3<M^5`.

### Negative a<=0: general estimates

Put `H=ht>=2`. The formula for `e`, together with `e<d`, forces `l>H`. Also

\[
d\ge hu+2\ge2hl+h+2.
\]

It follows that

\[
M\ge(2H-1)l+2H+2t+v
\ge2H^2+3H+2t-1+v
\ge2H^2+3H+3.
\]

This yields `M^2>32H^3`. For `H=2` it is the numerical inequality `17^2>32*2^3`. For `H>=3`, set `w=H-3`; then

\[
(2H^2+3H+3)^2-32H^3
=4w^4+28w^3+57w^2+36w+36>0.
\]

Moreover `2l<d`, `t>=2`, and the identity for `M` imply `3d<2M`, hence `3p<5M`. The abundance satisfies `E<t(h+1)p`.

### Negative a<=0 with h>=2

Here `2(h+1)<=3h`, so `2E<5HM`. Consequently

\[
8E^3<125H^3M^3<{125\over32}M^5,
\]

which is stronger than `E^3<M^5`.

### Negative a<=0 with h=1 and t>=3

The sharper lower bound becomes `M>=2t^2+5t-1`, and `3E<10tM`.
For `z=t-3>=0`,

\[
27(2t^2+5t-1)^2-1000t^3
=108z^4+836z^3+2259z^2+2376z+648>0.
\]

Thus `1000t^3<27M^2`, which combined with `(3E)^3<(10tM)^3` gives `E^3<M^5`.

### Negative a<=0 with h=1 and t=2

The preceding estimates give `l>=3` and `M>=3l+8+v>=17`.
If `M=17`, equality forces `l=3,v=0,d=9`. Then

\[
u=9+a,\qquad e=6-9a.
\]

Since `a<=0` and `e<9`, necessarily `a=0`; this contradicts `e>u`.
Hence `M>=18`. The bound `3E<20M` now gives

\[
27E^3<8000M^3<27M^5
\]

because `27M^2>=27*18^2=8748>8000`.

## Maximizing the one-parameter ratio

Write

\[
m(t)=t^3+t^2+t,\quad
f(t)=t^5+2t^4+t^3+t^2-1,\quad
R(t)=f(t)^3/m(t)^5.
\]

For real `t>=2`, the sign of its derivative is the sign of

\[
P(t)=3f'(t)m(t)-5m'(t)f(t)
=-t^6+8t^5+4t^4+16t^2+10t+5.
\]

For `2<=t<=8`, this is positive since its first two terms are `t^5(8-t)>=0` and every other term is positive.
For `t>=9`, setting `z=t-9` gives

\[
P(z+9)=-z^6-46z^5-851z^4-7956z^3-38135z^2-79892z-31414<0.
\]

Therefore the maximum over integer `t>=2` is at `8` or `9`. Exact rational comparison gives `R(8)<R(9)`, so the maximum is at `9`.

A calculus-free certificate for the last step is also available. Let

\[
Q(t)=388697347592000\,m(t)^5-368484741360099\,f(t)^3.
\]

Direct integer calculation gives `Q(t)>0` for `2<=t<=8`, `Q(9)=0`, and all coefficients of `Q(z+9)` are nonnegative, with every coefficient of positive degree strictly positive. The exact coefficient list, in decreasing degree 15 through 0, is:

```text
20212606231901
2461280131106041
138516269610521676
4771913893515287799
112324550412333806982
1908877777241390541075
24117129813742835932737
229669030771837530438138
1652156296503425064481998
8899875093378508441765024
35136532213550783367034076
97683281756454063676897800
177902426214904397591376792
184008801376938821961983760
75277738672593293958357600
0
```

## Reproducible computation

`constant_scan.cpp` uses exact integer arithmetic and exact rational comparison. Its documented domain is `3<=N<=1000`; this bound keeps all stored `int64` quantities and `__int128` comparison products within range.

```sh
g++ -O3 -std=c++17 constant_scan.cpp -o constant_scan
./constant_scan 1000 > constant_scan_1000.log 2> constant_scan_1000_progress.log
```

The scan checks every `2<=d<M`, `p=M+d`, and

\[
p<q\le\left\lfloor{M(p+1)\over d+1}\right\rfloor,
\]

which is exactly the condition `E>=q`. It accepts a tuple precisely when `(E-cq) mod p>M` for every `0<=c<=floor(E/q)`. This is equivalent to BlockFree: `E<Mp` and `E<Mq` ensure that a residue at most `M` would give all three permitted coefficients at most `M`.

The full run checked **1,720,230,731** candidates and found **648,891** block-free tuples. No primality or parity restriction was used.

| Branch | Count | Maximum E^3/M^5 | (M,d,p,q,E) |
|---|---:|---:|---|
| All positive | 523,924 | 1.0548533058853267 | (819,82,901,8119,72980) |
| Positive l>=2 | 496,244 | 0.433783... | (37,15,52,110,311) |
| Negative a>=1 | 15,292 | 0.450911... | (753,58,811,9718,47792) |
| Negative a<=0 | 109,675 | 0.115186... | (25,13,38,67,104) |
| Dyadic M+1, both signs | not separately counted | 0.874873... | (511,57,568,4553,31238) |

The scan independently supports the branch inequalities but is not a proof for unbounded `M`. Both signed-orbit reductions and the exact family maximum are now separately Lean verified; the combined global theorem is the final assembly step. The previously verified milestone `2E^3<3M^5` remains available independently.
