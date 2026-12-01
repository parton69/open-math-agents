## Research continuation: uniform density one for the high-excess cubic bound

Let `U(k)` assert that every weird number `n=2^k p q`, with `k≥1`, distinct odd primes `p<q`, integer excess `E=σ(n)-2n`, and **`E≥q`**, satisfies

`E³ < (2^(k+1)-1)⁵`.

The new mathematical result strengthens the previously reported 7/9 density bound: **the exceptional exponents have upper Banach density zero**. Equivalently, for every `ε>0`, every sufficiently long interval of exponents has at most an `ε` proportion of exceptions, uniformly in its starting point. This counts exponents with a uniform property over prime tuples; it does not count weird integers and does not assert finitely many exceptions.

### Argument and published external input

The verified arithmetic obstruction to failure is a divisor `t|M`, with `M=2^(k+1)-1`, satisfying `2≤t<M`, `t³+t²+t≤M` and `M²<(t(t+1))³`. Two obstructions at cores `M` and `A³(M+1)-1` give bounded integers `0<b<A`, `-A²-b²<c<2Ab`, `c+b²<3Ab`, and

`Q(t)=A²b(M+1)`, where

`Q(X)=A²bX³+A(c+b²)X²+(bc+A³-1)X+A²b`.

For fixed `A`, this is a finite polynomial family. Its normalized cubic has constant coefficient one and quadratic coefficient less than three, so it has at least two distinct complex roots. Theorem 2.2 of Bugeaud–Evertse–Győry, *S-parts of values of univariate polynomials, binary forms and decomposable forms at integral points* ([arXiv:1708.08290](https://arxiv.org/abs/1708.08290)), therefore gives only finitely many obstruction pairs at every fixed spacing `3r`, by setting `A=2^r`. An elementary separation and counting argument then gives uniform density zero for the obstruction exponents, hence the stated theorem for actual weird tuples.

This is an unconditional mathematical argument using an established external theorem. **Its complete unconditional Lean formalization is not claimed.**

### Exact Lean frontier

Eight new modules verify the bounded-polynomial reduction, the bridge to actual `Nat.Weird`, all counting steps, the two-distinct-roots condition, and the specialization of a general polynomial pure-power-value finiteness statement. The final theorem is

`unit_uniform_density_one_of_polynomial_power_finiteness`

with the explicit parameter `PolynomialPowerValueFiniteness`: for a nonzero integer polynomial with two distinct complex roots and fixed integers `m>0`, `g≥2`, finitely many nonnegative exponents `k` admit an integer solution of `f(t)=m g^k`. This general consequence of the cited theorem is the sole remaining external formal input. It is not declared as an axiom. The specialization uses `m=2A²b`, `g=2` and is kernel-checked.

All eight modules passed Lean 4.33.1 with both autoImplicit options disabled. Their 14 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`, in addition to the stated theorem parameters. The archive includes the full paper derivation, exact statements, source hashes, build logs, a separate mathematical proof audit, and a portable reproduction script. The first five modules and their original audit remain unchanged; the root-condition addendum documents the three later modules.

A separate exact integer scan found no near-cube obstruction for `M=2^m-1`, `1≤m≤10000`. Every cube-root bracket was verified, and the code and per-exponent data are included. This is finite computational evidence, not a Lean certificate or an infinite nonexistence theorem.

### Catalogue integration status

The strengthened `6g(g-2)≤p` endpoint reduction has now passed the **unmodified official local checker**, including its exact parent guard. On fetched upstream main `32743308fc735b76dbe42626e7a5b86f2741cdb1`, its R3 slot and the separate high-valuation odd R2 slot are available, and all checked prerequisites are byte-identical to the local copies. No new PR or merge is claimed by this comment. The odd reduction's official local check stopped while building an existing prerequisite; its exact-parent development harness passed. The compact child certificate is still undergoing its complete resource check. Child submissions will wait for their exact parents to be merged, as the platform requires. PR #149992 is unchanged.

The literature search has not established exhaustive novelty. Independent mathematical, formal and prior-art review is welcome. Neither open part of Erdős 470 is solved.

**Updated archive:** 654 files, 1,261,280 bytes; SHA-256 `32a7db8b7e97c09f7494559d3ffa29c2909c30f5852a84c925996b028233465e`. It preserves all 442 previously published research files byte for byte. The included portable verification script writes module outputs to Lake's build directory.

Contributor: Maurizio Parton (@parton69), research and formalization with ChatGPT. Existing attribution and Apache-2.0 licensing are preserved.

[weird470-integration-2026-11-30.zip](https://github.com/user-attachments/files/35648721/weird470-integration-2026-11-30.zip)
