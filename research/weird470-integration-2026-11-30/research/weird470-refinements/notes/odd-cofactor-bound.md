# A valuation-sensitive structural lower bound

> Historical verified stage. The completed [valuation-17 classification](odd-valuation17-classification.md) strengthens these structural conclusions. Its odd-weird corollary is already covered by Fang's size-and-excess region; see the [final novelty review](final-novelty-review-2026-11-30.md), Section 9.


For an odd primitive abundant integer `n`, assume at least six distinct prime factors and that the largest prime has exponent at least two. Here primitive abundant means that every proper divisor is deficient. Put `a=v_3(n)`.

The completed exponent-18 cofactor certificate yields the more general theorem

\[
\boxed{a\ge18\quad\Longrightarrow\quad
n\ge 2581174791714\cdot3^a.}
\]

This is formalized in `OddCofactorBound.lean`, namespace `OddHighExponent.SizeBound`. It uses the existing certificate and does not need a further finite search. In particular, for each integer `A≥18`, the specified class with `v_3(n)≥A` contains no number below `2581174791714·3^A`.

| A | Exact excluded upper endpoint |
|---:|---:|
| 18 | 1000000000000311028146 |
| 19 | 3000000000000933084438 |
| 20 | 9000000000002799253314 |
| 21 | 27000000000008397759942 |
| 22 | 81000000000025193279826 |

The endpoint is strict in the exclusion statement: no such number is **below** it. At `A=20` this implies absence below `9·10^21`, a larger range than the earlier fixed `10^21` H4 slice.

## Why the existing certificate suffices

Write `n=3^a m` with `3∤m`, and let `s=σ(m)`. Abundance of `n` and deficiency of its proper divisor `n/3` imply, for every `a≥18`,

\[
4m<3s,\qquad 387420488s<516560652m.
\]

The checked certificate excludes all such cofactors with
`0<m<2581174791714`, at least five distinct odd primes, and a repeated largest prime. The old proof's assumption `n<10^21` was used only to obtain this cofactor size restriction. Replacing it by `n<3^a·2581174791714` gives the same contradiction directly.

All remaining conditions are transferred using the actual sorted prime factorization of `n`. There is no hidden absolute bound on `n` in `cofactor_lower_bound`.

## Scope and verification

This improves the excluded numerical range **for the specified primitive-abundant structural class**. It does not raise Fang's global lower bound for odd weird numbers and does not eliminate arbitrary odd weird numbers merely because they have a large valuation of three. Primitive weirdness and primitive abundance are different conditions.

The source, four exported theorems, two exact expanded statement guards, and their axiom reports passed Lean 4.33.1 with the pinned dependencies. Only `propext`, `Classical.choice`, and `Quot.sound` occur. The mathematical extension was independently reviewed against the actual `Admissible` and `cofactor_impossible` statements.
