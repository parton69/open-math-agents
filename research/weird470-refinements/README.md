# Weird numbers: abundance, residue constructions, and Erdős 470

Research prepared for Maurizio Parton (`@parton69`), 30 November 2026, with ChatGPT and collaborating mathematical agents. Lean 4.33.1; Apache-2.0. This continues [Iannucci abundance issue #149404](https://github.com/lefttosolve2/open-math-agents/issues/149404) and examines the odd-number program behind [PR #149992](https://github.com/lefttosolve2/open-math-agents/pull/149992).

**These are proved refinements and constructions, not a solution of either open part of Erdős 470.** All claims below about actual weird numbers have bridges to Mathlib's `Nat.Weird`. Arithmetic model results and unproved prime-existence conditions are identified separately. The literature search found no matching statement for the principal new abundance bounds; this is a reason to seek independent mathematical review, not a guarantee of priority.

## Setup

Throughout the even-number results,

\[
n=2^kpq,\qquad k\ge1,\qquad p<q\text{ distinct odd primes},
\]

and

\[
M=2^{k+1}-1,\qquad d=p-M,\qquad E=\sigma(n)-2n.
\]

The excess `E` is an integer difference, not truncated natural subtraction in the final theorem statements. A weird number is abundant but cannot be written as the sum of distinct proper divisors. For this family, weirdness gives

\[
2\le d<M,\quad E=M(p+1)-dq>0,
\]

and forbids a representation

\[
E=a+bp+cq,\qquad 0\le a,b,c\le M.
\]

We call this last property `BlockFree`. The divisor blocks are classical, appearing in Pajunen and Iannucci. Both the necessity and a sufficient bridge to actual weirdness are proved in the accompanying Lean files.

## 1. A square-root abundance bound for every weird prime tuple

Without a condition comparing the excess with `q`,

\[
\boxed{E^2<Mpq=2n-pq<2n.}
\]

In particular, `E<sqrt(2n)`. The exact integer inequality is proved in `SquareRootAbundance.lean`, with both the unrestricted arithmetic-model theorem and the bridges to Mathlib's actual `Nat.Weird`. The hypotheses on `n=2^kpq`, `k≥1`, and distinct odd primes remain essential.

If `E<q`, the proof uses the elementary inequality `E<Mp`, giving `E²<Eq<Mpq`. If `E≥q`, the signed residue-orbit decomposition applies. In its positive branch, `E<t(h+1)p`, `q>tp`, and `M≥t(h+1)²` give the result. In the negative branch, the corresponding inequalities are `q>(t-1)p` and `M(t-1)≥t²(h+1)²`. Each scale comparison follows from explicit positive-polynomial identities already implicit in the orbit structure. This proves a single bound across both regimes.

The certified 51-digit example in section 7 satisfies the exact comparison

\[
1999n<1000E^2<2000n,
\qquad E^2/n=1.999282885694990247\ldots.
\]

`SquareRootExample.lean` verifies the actual divisor sum, excess, primitive weirdness, and these inequalities. It is a near-extremal example, not a size record or a proof of an infinite prime family.

The coefficient one in both `E²/(Mpq)` and `E²/((M+1)pq)` is optimal in the arithmetic model even when `M=2^(3m)-1` and `E≥q`. `SquareRootSharpness.lean` constructs a dyadic witness exceeding any proposed rational coefficient below one. The factors `p,q` are not required to be prime in this sharpness theorem, so it does not prove an asymptotic supremum among actual weird numbers.

See [the square-root proof and prior-art comparison](notes/square-root-abundance.md). The square-root and cubic estimates measure different things: the former uses the full number `n`, whereas the latter fixes the power-of-two core `M` and separates the two excess regimes.

## 2. A one-fifth abundance bound outside the Fermat exception

If `n` is weird and

\[
p\ne M+2=2^{k+1}+1,
\]

then

\[
\boxed{5E<M(M+5).}
\]

This improves the leading coefficient in the previously formalized Iannucci bound from one third to one fifth. The old proof remains included, unchanged, as `IannucciBound.lean`. The new theorem is `ImprovedAbundance.weird_abundance_nonfermat`.

The exception is precise. A prime of the form `2^(k+1)+1` can exist only when `k+1` is a power of two. Consequently the one-fifth bound holds without any extra condition on `p` when `k+1` is not a power of two; this consequence is also formalized.

Using `E=M²+M-d(q-M)`, the bound is equivalently

\[
5(p-M)(q-M)>4M^2.
\]

The proof reduces a hypothetical counterexample to a short signed residue orbit. A finite kernel-checked classification leaves seven possible non-dyadic moduli, namely `11, 21, 23, 39, 45, 51, 59`. None is `2^r-1`. The finite classification uses proof-producing Lean tactics; it is not an unchecked external search.

See [the one-fifth note](notes/one-fifth.md) for the full arithmetic argument and the exceptional tuples.

## 3. The optimal cubic bound in the arithmetic model

The complete formalized dichotomy is

\[
\boxed{
\begin{aligned}
E<q&\quad\Longrightarrow\quad(d+1)E<M(M+d+1),\\
E\ge q&\quad\Longrightarrow\quad E^3<C_*M^5,\\
C_*&=\frac{388697347592000}{368484741360099}
 =1.0548533058853267\ldots.
\end{aligned}}
\]

Thus, for actual weird numbers in the second case, `E<C_*^(1/3) M^(5/3)`, with coefficient approximately `1.017959945`. The qualifier `E≥q` is essential to the theorem as stated; no uniform subquadratic bound for every weird number is asserted. The arithmetic bound is `WeirdAbundance.Optimal.block_free_subquadratic`. The strict actual-number theorem is `WeirdAbundance.OptimalEquality.weird_abundance_subquadratic_strict`; its companion `weird_strict_dichotomy` supplies the displayed alternatives.

The arithmetic theorem uses only `3≤M`, `2≤d<M`, `p=M+d<q`, `E>0`, `E≥q`, the excess identity, and `BlockFree`. It imposes neither primality nor parity nor a power-of-two core. Its inequality is non-strict: `E³≤C_*M⁵`. **The constant is optimal for precisely this arithmetic class.** All those hypotheses hold at

\[
(M,d,p,q,E)=(819,82,901,8119,72980),
\]

where `72980³=388697347592000` and `819⁵=368484741360099`. The formal theorems `sharp_example` and `uniform_coefficient_lower_bound` verify attainment and its consequence for any putative uniform rational coefficient. `OptimalEquality.equality_iff` additionally proves that this is the unique equality tuple in the entire arithmetic model, not only in the one-parameter family. This is not an actual weird prime tuple: `820` is not a power of two, and `901=17·53` is composite. The composite value of `p` is precisely what makes the actual-prime inequality strict. Optimality of the supremum for actual weird numbers remains open; strictness at each individual tuple alone does not determine that supremum. See [the rigidity proof and strict corollaries](notes/optimal-equality.md).

### Why the exact constant appears

Write `h=floor(E/q)`. The forbidden representation forces the successive residues `(E-cq) mod p` to remain in the short interval `(M,p)`, with a constant signed step. `GeneralAbundance.lean` formalizes this structural reduction.

The final proof first shows that **every negative orbit**, and every positive orbit with auxiliary multiplicity `l≥2`, has the stronger bound `E³<M⁵`. These are the results in `OptimalNegative.lean` and `OptimalPositive.large_ell_bound`.

For the remaining positive branch `l=1`, exact integer identities give

\[
M=td+B,\qquad
E=((t+1)B-1)d+B^2+B,
\qquad t+2\le B\le t^2,\quad d\ge B+1.
\]

For fixed `t,B`, the ratio `E³/M⁵` cannot increase when `d` increases. After replacing `d` by `B+1`, that ratio cannot decrease when `B` increases. The largest possible ratio therefore reduces to the explicit family

\[
m(t)=t^3+t^2+t,\qquad f(t)=t^5+2t^4+t^3+t^2-1,
\quad t\in\mathbb Z,\ t\ge2.
\]

`OptimalMonotonicity.lean` proves both comparisons by integer polynomial identities and cross-multiplication, without numerical optimization or calculus. `SharpModelMaximum.lean` then proves that `f(t)³/m(t)⁵` has its unique integer maximum at `t=9`. For `t≥9`, its certificate is

\[
388697347592000\,m(t)^5-368484741360099\,f(t)^3
=(t-9)P(t-9),
\]

where every coefficient of the degree-14 polynomial `P` is positive. The seven remaining cases `2≤t≤8` are exact integer calculations. The final module combines these branches, supplies the actual `Nat.Weird` bridge, and verifies attainment.

The earlier constants `64` and `3/2`, which led to the exact result, remain independently proved in `GeneralAbundance.lean` and `SharperAbundance.lean`. Their notes preserve the development; the [complete optimal-constant proof](notes/optimal-constant-hand-analysis.md) and [integer monotonicity certificates](notes/optimal-monotonicity.md) explain the final argument.

### Scope of the exponent sharpness statement

The same family, with `d=t²+1`, `p=m(t)+d`, `q=tp+t+1`, and `E=t²p-1`, is formally proved block-free and satisfies `M⁵≤32E³`. Thus the exponent `5/3` cannot be lowered uniformly in the arithmetic model.

Here `M+1=(t+1)(t²+1)` is not a power of two for `t≥2`. The dyadic construction in section 7 removes this limitation on the core and again has the `M^(5/3)` scale. Infinitely many simultaneous prime pairs remain unproved, so neither construction establishes asymptotic sharpness along actual weird numbers.

## 4. Coefficient one for special cores and a divisor obstruction

The same analysis identifies a necessary condition for a tuple with `E≥q` to satisfy `E³≥M⁵`. There must be an integer `t` with

\[
\boxed{2\le t<M,\quad t\mid M,\quad
 t^3+t^2+t\le M,\quad M^2<(t(t+1))^3.}
\]

This is the theorem `PrimeCore.supercritical_has_near_cube_divisor` in `PrimeCoreAbundance.lean`. The interval forces `t` to be `floor(cuberoot(M))`; its divisibility is therefore a strong restriction on the core.

The verified consequences include

\[
\boxed{E\ge q\quad\Longrightarrow\quad E^3<M^5}
\]

whenever `M` is a prime, a prime power, or `x³-1` for an integer `x≥2`. For actual weird prime tuples, this applies in particular when `M=2^(k+1)-1` is prime or when `3|(k+1)`.

For the last case, the lower interval bound forces `t≤x-1`, while the upper one would imply
`(x³-1)²<(x(x-1))³`. Their difference is `x³(3x²-3x-1)+1>0`, a contradiction. This is an unbounded algebraic proof, not a finite scan.

The condition `E≥q` cannot be removed: the known arithmetic example `n=2^6·131·3373` has prime core `M=127`, excess `E=3272<3373`, and `E³>M⁵`.

The coefficient one is optimal in the arithmetic subclass `M=2^(3m)-1`. `UnitConstantSharpness.lean` proves that every smaller rational coefficient is violated by the dyadic construction of section 7. This is sharpness for that arithmetic subclass, not for actual prime tuples or for the separate prime-core and prime-power subclasses. See [the exact deficit estimates and sharpness proof](notes/unit-constant-sharpness.md).

An additional exact integer scan found no permitted near-cube divisor for `M=2^N-1`, `2≤N≤5000`. This supports the broader dyadic coefficient-one conjecture, but is not an unbounded theorem or a Lean certificate. The source and result are in `computation/near_cube_core_scan.py` and its JSON output. See [the structural proof](notes/prime-core-abundance.md).

## 5. Small offsets force the elementary regime

A further residue argument proves

\[
\boxed{d(d-2)\le M\quad\Longrightarrow\quad E<q.}
\]

In terms of `T=2^(k+1)`, the hypothesis is `(p-T)²≤T`. Thus a smaller prime lying in this square-root window necessarily falls in the first branch of the dichotomy, and satisfies the sharper, offset-dependent estimate

\[
(d+1)E<M(M+d+1).
\]

For a hypothetical second-branch orbit, its step `s` satisfies `2≤|s|≤d-2`. A nonzero integer `d(s+1)-e` is divisible by `p`, although its absolute size is too small under the displayed condition. This proves the contradiction without primality assumptions in the arithmetic lemma.

See `SmallOffset.lean` and [its note](notes/small-offset.md).

### An additional linear improvement for offset four

When

\[
k\ge7,\qquad 4\mid k+1,\qquad p=M+4,
\]

primality of the larger factor improves the bound further:

\[
\boxed{5E\le M^2-21M-110.}
\]

The small-offset criterion first gives `E<q`. The top two arithmetically admissible excess values would force explicit composite factorizations of `q`, and hence are excluded. The formal proof is `WeirdAbundance.PrimeFourGap.weird_four_gap_linear`; [the note](notes/prime-four-gap.md) displays those factorizations.

The tempting arithmetic family approaching one fifth at `p=M+4`, with `k+1` divisible by four, therefore cannot be used to claim infinitely many prime pairs. Its largest factor splits explicitly after the smallest case. This obstruction is recorded in the construction note.

## 6. Localization and bounds along exponent progressions

The optimal dichotomy has the following quantitative consequence, proved for actual prime tuples in `OptimalEqualityStability.lean`:

\[
\boxed{C_*r^3\le M,\quad E\ge M^2/r
\quad\Longrightarrow\quad E<q\text{ and }p-M<r}
\]

for each integer `r≥1`. The scale is inclusive for actual dyadic cores: its numerator is even while its denominator and `M` are odd, so equality at that scale is impossible. `OptimalStability.lean` retains the more general arithmetic version with strict scale. No optimality claim is made for the localization threshold itself. The earlier inclusive condition `3r³≤2M` remains available in `SharperStability.lean`. Thus quadratic-size excess can only occur at finitely many offsets from the power of two. A convenient related consequence is

\[
C_*r^3\le M,\quad r\le p-M+1
\quad\Longrightarrow\quad rE<M(M+r).
\]

For example, when `k=60t+1` with `t≥1`, the first six odd candidates after `T=2^(k+1)` are composite. The respective offsets `1,3,5,7,9,11` have the fixed divisors `5,7,3,11,13,3`, since `k+1=60t+2`. Hence `p≥T+13`, and

\[
\boxed{15E<M(M+15).}
\]

This is formalized in `ExponentProgressions.lean`. It is a necessary bound on any weird number at those exponents; it does not assert that a weird number exists at each exponent. The elementary modular construction is classical in nature; the point here is its use with the newly proved abundance bounds.

The general version is also formalized. For each integer `r≥1`, put

\[
L=(2r+4)!,\qquad k_t=L\bigl(t+64(2r)^3+1\bigr)+1\quad(t\ge0).
\]

Every weird `2^(k_t)pq` then satisfies the pure bound

\[
\boxed{rE<M^2.}
\]

`GeneralProgressions.lean` proves both the elementary prime-free intervals, using Euler's theorem, and this actual-weird consequence. The progression of exponents is infinite, but no existence assertion for weird numbers on it is made. See [the general progression note](notes/general-progressions.md).

## 7. A constructive family in the regime E ≥ q

Let integers `t,r,z,d` satisfy

\[
1\le r,\quad1\le z,\quad r+z\le t,\qquad
M=td+(t+1)r+z,\qquad d>(t+1)r+z.
\]

Set

\[
p=M+d,\qquad q=tp+t+1.
\]

If `M=2^(k+1)-1` and both `p,q` are prime, then `2^kpq` is primitive weird, with `E≥q`. The `z=1` case is proved in `Construction.lean`; `ResidueFamily.lean` proves the general statement using the same certificate.

Indeed, put

\[
A=(t+1)r+z,\qquad e=d-A>0.
\]

Then `E=Ap-e`, and after subtracting `c q` for `0≤c≤r`, the residues modulo `p` remain strictly between `M` and `p`. A forbidden representation would require a multiple of `p` strictly between zero and `p`. The proof also verifies the larger coefficients and the converse divisor bridge, rather than merely testing the residue pattern numerically.

The construction lies outside Pajunen's 1980 Theorem 2, whose hypotheses force `E<q`, and outside the direct two-prime application of the 2016 Amato–Hasler–Melfi–Parton gap criterion. This separates it from those stated sufficient criteria, while preserving their credit for the underlying divisor methods. It does not prove that its two polynomial prime tests succeed infinitely often.

The first three rows below are fully kernel-certified examples of this residue family. The two rows with `k=15` are independently certified examples in the complementary regime `E<q`, included to illustrate the one-third and one-fifth abundance scales:

| k | p | q | E | Role |
|---:|---:|---:|---:|---|
| 7 | 281 | 2539 | 5896 | Basic parameter family |
| 8 | 569 | 4561 | 26732 | E ≥ q |
| 9 | 1277 | 5113 | 8692 | The z=2 extension |
| 15 | 65537 | 1433916791 | 1427199248 | E < q; one-third scale, exceptional p |
| 15 | 65539 | 862050851 | 846960496 | E < q; one-fifth scale |

No discovery or record claim is made for these numbers. In particular, the `k=9` example already appears in Iannucci's tables.

### A dyadic family at the five-thirds scale

For `x=2^m≥32`, choose

\[
M=x^3-1,\quad t=x+3,\quad r=x-26,\quad d=x^2-4x+34.
\]

The exact identity `M=t(d+r)+r+1` places these parameters in the construction. Its two prospective primes are

\[
p=x^3+x^2-4x+33,\qquad q=x^4+4x^3-x^2+22x+103,
\]

and the excess polynomial is

\[
E=x^5-21x^4-129x^3+18x^2-332x-3536.
\]

`DyadicFamily.lean` proves the arithmetic certificate and, for `x≥64`, the inequalities `x^5/2<E<x^5` and `M^5<8E^3`. In particular, the five-thirds exponent is necessary even in the arithmetic model with an actual power-of-two core. The general primitive-weird conclusion still assumes that both displayed factors are prime.

For `m=17`, that primality condition has been fully certified in Lean:

\[
\begin{aligned}
p&=2251816993030177,\\
q&=295156912361430581351,\\
n=2^{50}pq&=748317383223732898679700898642448278997389958709248,\\
E&=38679427831177500409983536.
\end{aligned}
\]

Here `E/M^(5/3)≈0.999840`. `DyadicPrimes.lean` contains Lucas primality certificates for both primes, their required intermediate prime factors, the actual primitive-weird conclusion, and the exact excess. This example was obtained and certified during the present investigation. Exact-number searches found no earlier listing; no priority or size-record claim is made.

The variable-parameter extension in `DyadicGeneral.lean` replaces the fixed 3 by `c≥3`:

\[
t=x+c,\quad r=x+c-c^3-2,\quad
d=x^2-(c+1)x+c^3+c^2-c+1,
\]

with `x≥c³-c+3`. The parameter identity and conditional primitive weirdness are proved. For even `x`, numerical prime searches need odd `c`; all general theorem statements retain explicit primality assumptions. No fixed exponential subfamily is asserted to produce infinitely many prime pairs.

## 8. A quantitative improvement to conditional infinitude

Write `g(P)` for the gap from a prime `P` to the next prime. The formalized implication is

\[
\boxed{0<c,\quad6c^2<1,\quad
g(P)<c\sqrt P\text{ for all sufficiently large primes }P
\quad\Longrightarrow\quad
\text{infinitely many primitive weird numbers}.}
\]

In particular, `c=2/5` suffices. Melfi's published convenient coefficient was `1/10`; the accepted Left to Solve proof by `@biondadave` formalized that consequence and a stronger intermediate arithmetic criterion. We reuse and explicitly credit that accepted proof in `MelfiBase.lean`. `PrimeGapImproved.lean` contains the new constants and the actual `Set.Infinite Erdos470.PrimitiveWeird` conclusion.

For the general coefficient, choose a real `d` with `2c<d` and `d(d+c)<1`, then find primes immediately above `X` and `X-d√X`, with `X` a suitable power of two. Their distances fit the existing forbidden subset-sum interval. Such a `d` exists exactly in the strict range `6c²<1` for this argument. The endpoint `1/√6` is a limitation of this two-interval estimate, not a proved best possible constant for Erdős 470.

A separate exact endpoint improvement, with `k,a,b` nonnegative integers, says that primes

\[
p=X-a,\quad q=X+b,\quad X=2^{k+2},\quad b+3<a
\]

give a primitive weird number when

\[
\boxed{a(a+b)<X+2b+2.}
\]

This extends the already accepted sufficient inequality `a(a+b)<X`. It is an exact condition for the excess to lie in the particular gap used by this argument, not a characterization of every weird number. The known example `k=11,a=69,b=51` passes the improved criterion and fails the old one; its primitive weirdness is kernel-certified.

**The prime-gap premise remains unproved.** Current literature includes Runbo Li's exponent `0.52` result for short intervals; an exponent larger than `1/2` does not imply the fixed-coefficient square-root hypothesis here. Neither RH alone nor the existing unconditional short-interval result has been asserted to close this gap.

## 9. Complete classification in an odd primitive-abundant cofactor window

Here primitive abundant means **abundant with every proper divisor deficient**. Suppose `n` is odd, primitive abundant, has at least six distinct prime factors, and has its largest prime factor repeated. Put

\[
a=v_3(n),\qquad m=n/3^a,\qquad B=7743524375140.
\]

The completed certificate proves an exact classification, with no absolute size cutoff on `n`: if `a≥17` and `m<B`, then `n` is precisely one of

\[
\begin{aligned}
N_1&=588559703517797997645
 =3^{17}\cdot5\cdot11\cdot67\cdot331\cdot1933^2,\\
N_2&=746118080608592159775
 =3^{17}\cdot5^2\cdot17\cdot131\cdot151\cdot829^2,\\
N_3&=8777178125762635070955
 =3^{19}\cdot5\cdot11\cdot61\cdot643\cdot1871^2.
\end{aligned}
\]

The converse is verified too: `OddValuation17.Unbounded.small_cofactor_slice_iff` states the exact equivalence. All three examples are independently certified primitive abundant and pseudoperfect, hence not weird. Their complementary excess subsets have eight, six, and eight divisors respectively. No priority or numerical-record claim is made for these examples.

### A sharp cofactor bound

For the same structural class with `a≥18`,

\[
\boxed{m\ge7551810306865,}
\]

with equality **if and only if `n=N_3`**. This is a minimum of the cofactor, not a claim that `N_3` is the smallest total number in the entire class. If `a≥18` and `a≠19`, the stronger bound `m≥B` holds. Having at least seven distinct prime factors also forces `m≥B` already at `a≥17`, because all three exceptions have exactly six.

Consequently the primitive-abundant structural class is absent below `3·10^21` when `a≥18`, and below `27·10^21` when `a≥20`. Exact formal endpoints are `3000000000000158243460` and `27000000000001424191140`.

The old fixed-size slice `n<10^21` contains exactly `N_1,N_2` at valuation at least 17. Therefore no primitive abundant number in that slice has valuation at least 18. This strengthens the earlier H4 threshold 20 and proves that threshold 18 cannot be lowered for the pure primitive-abundant absence assertion.

### Primitive weird corollary and prior-art boundary

`OddValuation17PrimitiveWeird.lean` proves the equivalence between the usual primitive-weird definition (weird with no proper weird divisor) and weird with every proper divisor deficient. The proof uses closure of pseudoperfect numbers under taking multiples. Thus an odd primitive weird number with the same prime-factor conditions and `a≥17` must satisfy

\[
\boxed{n\ge7743524375140\cdot3^{v_3(n)}.}
\]

This does not apply to arbitrary odd weird numbers without the stated primitivity and factor hypotheses. Passing to a primitive divisor can change both the valuation and the multiplicity of the largest prime.

**This weird-exclusion corollary is already numerically covered by Fang's Theorem 1.2.** For a primitive abundant number in the tested cofactor window, write `S=σ(m)` and `δ=3S-4m≥1`. Deficiency of `n/3` gives `3^(a-1)δ<S`, so `E<S` and `n<3Sm`. The exact window bounds yield `E<1.033·10^13` and `n<2.4·10^26`, inside Fang's published exclusion region `n<10^28`, `E<10^14`. The research contribution is the explicit three-number primitive-abundant classification, its sharp cofactor bound and equality case, and the independent Lean certification. It is not a new odd-weird exclusion record.

### Certificate and reproducibility

The valuation-17 proof uses **279,528 states and 1,539 chunks**, in **193 certificate modules**. Including the checker, arithmetic bridges, theorem modules and audits, all **201 new modules** passed. Forty-four declaration audits, including nine exact statement guards, passed with only Lean's standard three axioms. Successful module checks totaled about 2,242 seconds; peak RSS was 6,096,128 KiB (about 5.81 GiB). A larger memory cap was required for one certificate module; the already checked source prefix was preserved unchanged.

The generator is untrusted. Lean proves checker soundness and checks every certificate, and regeneration in a different directory reproduced all 193 modules byte for byte. The [classification note](notes/odd-valuation17-classification.md), [novelty review](notes/final-novelty-review-2026-11-30.md), and `computation/odd_seventeen` contain the complete details.

The earlier exponent-18 proof remains included and verified independently, along with its [valuation-sensitive cofactor bound](notes/odd-cofactor-bound.md). It has 155,088 states and 517 chunks in 65 certificate modules. The previous exploration at valuation 17 is retained only as a dated research checkpoint; it is superseded by the completed classification.

## Computational cross-check

The independent exact C++ enumeration in [computation](computation) uses an Eratosthenes sieve and the complete residue criterion, not a probabilistic prime test or a heuristic subset-sum test. For `1≤k≤15`, it examines **521,573,677 abundant prime pairs** and finds **12,541 weird numbers**, including **3,759** with `E≥q`.

The CSV records the full count and extremal examples for each exponent. The enumeration was rerun after the new theorems: assertions check the old bound, the one-fifth bound, the constant-64 and constant-3/2 cubic bounds, and `E²<Mpq` on every weird pair. The stronger experimental cubic coefficient one also holds for every enumerated dyadic core with `E≥q`, hence confirms the proved `C_*` estimate in this finite range. This experimental check is not used to claim an unbounded coefficient-one theorem for arbitrary dyadic cores. The extended checking run used about 641 MiB and took 13.04 seconds in this environment; all counts and extrema were byte-for-byte identical to the initial run. These are independent checks of the mathematical formulas, not substitutes for the unbounded Lean proofs, and not claims of a new enumeration record.

The enumeration covers all prime pairs in the necessary range `M<p<2M` and `p<q≤floor((M(p+1)-1)/(p-M))`. The global sieve cap `M_max(M_max+3)/2` covers every such larger prime. The residue criterion is complete because `E<Mp<pq`: a subset summing to `E` cannot contain a divisor divisible by `pq`, and its remaining binary-block coefficients lie between zero and `M`. Additional assertions verify the small-offset criterion and the linear improvement at offset four.

A separate exact arithmetic scan, without primality or a binary-core restriction, checks **1,720,230,731 candidates** for `M≤1000` and finds **648,891** block-free tuples with `E≥q`. Its largest ratio is attained at `(M,d,p,q,E)=(819,82,901,8119,72980)`. `SharpModelMaximum.lean` proves that this is the unique maximum within the explicit one-parameter sharpness family:

\[
C_* = \frac{388697347592000}{368484741360099}\approx1.0548533.
\]

The computation suggested the exact constant and the branch structure. The complete reduction to `C_*`, its global upper bound, its attainment, and the bridge to actual weird numbers are now independently kernel checked in the optimal modules. The finite scan is discovery evidence; the formal proof holds for unbounded `M`. No optimality claim is made for actual weird numbers.

## Reproduction and verification

The standalone project is in [lean](lean). It pins:

| Component | Version / commit |
|---|---|
| Lean | 4.33.1 |
| formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Upstream OMA source snapshot | `e4deeb9337312c4d17a3235c4913c9d5a63c2e1f` |

With the matching Lean toolchain installed:

```bash
cd research/weird470-refinements/lean
lake exe cache get
../verify.sh
```

`verify.sh` builds the research modules sequentially and runs the explicit statement guards and axiom audits. The final package has 322 Lean source files, including both certificate families and the audit modules. Its retained audit logs contain 284 axiom reports (including repeated integration checks, not 284 distinct theorem claims). The principal declarations use only `propext`, `Classical.choice`, and `Quot.sound`; the checked source contains no proof admissions, new axioms, or `native_decide`. Formal-conjectures contains open statements in its own source, but the audited research theorems do not depend on their unproved declarations. The final aggregate audit also checks the literal canonical `Erdos470.PrimitiveWeird` definition. It passed in 74.69 seconds using a 7500 MB Lean memory cap, one thread, and no resident Lake wrapper; earlier 2400/4500 MB attempts exhausted their memory budgets during the aggregate import. The verification script therefore uses direct Lean for the audits with the larger cap. Allow enough RAM for that cap and the operating system.

From the package root (`cd ..` after the commands above), the earlier exponent-18 certificate can be regenerated with `python3 computation/odd/generate_certificate.py` and checked with `python3 computation/odd/check_modules.py --memory 4500`. The final valuation-17 classification uses `python3 computation/odd_seventeen/generate_certificate.py` followed by `python3 computation/odd_seventeen/check_modules.py --memory 7000`. These commands use paths relative to the package root. The latter resolves dependency paths once and invokes Lean directly to avoid an extra resident Lake process. The generators are untrusted; the soundness proofs and every generated certificate are checked by Lean.

This is a research package, not an official solved-target PR. Left to Solve's submission protocol requires an exact catalogue target and its already merged statement. The package deliberately preserves the distinction between a stronger research theorem, a verified local Lean proof, and an accepted catalogue solution. The original H4 PR's official CI acceptance is independent of this package.

## Literature, attribution, and unresolved questions

The [literature and novelty notes](notes/literature-and-novelty.md) give primary references, exact comparisons, inaccessible-source limitations, and the state of related problems. The core sources are Benkoski–Erdős (1974), Pajunen (1980), Iannucci (2015), Melfi (2015), Amato–Hasler–Melfi–Parton (2016 and 2019), Fang (2022), and the 2026 related sigma-equation and high-abundancy work. The accepted OMA contributions by `@ivillar` and `@biondadave` are credited in the files where their divisor and primitivity arguments are reused.

Unconditional infinitude of primitive weird numbers and existence of an odd weird number remain unresolved here. The most useful open questions exposed by this work are whether the coefficient-one cubic bound holds for every dyadic core, whether actual prime tuples can approach the sharp arithmetic square-root or cubic coefficients, how often the residue family yields two primes, and how much of the odd primitive-abundant search can be replaced by reusable structural lemmas.
