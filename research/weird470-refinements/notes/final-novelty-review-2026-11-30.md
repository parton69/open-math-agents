# Final novelty and current-state review

**Date:** 30 November 2026. Final direct refresh of the two original GitHub submissions: **17:12 UTC**. This report records a targeted prior-art search, not an exhaustive novelty certification. It does not announce a solution of Erdős problem 470.

## 1. Results whose novelty was checked

For an actual weird number \(n=2^k p q\), with \(k\ge1\) and distinct odd primes \(p<q\), write
\[
M=2^{k+1}-1,\qquad d=p-M,\qquad E=\sigma(n)-2n.
\]

The cubic abundance statement has a necessary qualification: **its subquadratic branch assumes \(E\ge q\)**. In that branch,
\[
368484741360099 E^3\le388697347592000 M^5.
\]
The coefficient \(C_*=388697347592000/368484741360099\approx1.0548533058853267\) is optimal in the following more general arithmetic model: integer parameters \(3\le M\), \(2\le d<M\), \(p=M+d<q\), \(E=M(p+1)-dq\ge q\), for which no integers \(0\le a,b,c\le M\) satisfy \(E=a+bp+cq\). Equality occurs at
\[
(M,d,p,q,E)=(819,82,901,8119,72980).
\]
This extremizer is **not** an actual weird prime tuple: \(820\) is not a power of two and \(901=17\cdot53\). The optimality assertion must remain attached to the arithmetic model. The dyadic construction also shows that the exponent \(5/3\) cannot be reduced in that model even when \(M+1\) is a power of two. It does not establish infinitely many simultaneous prime pairs, hence does not establish exponent optimality along actual weird numbers. The complementary branch is \(E<q\), with \((d+1)E<M(M+d+1)\).

A separate theorem applies directly to **all actual weird numbers of the indicated prime form** outside the exceptional first-prime value:
\[
p\ne M+2\quad\Longrightarrow\quad5E<M(M+5).
\]
This is a leading quadratic coefficient of \(1/5\), with a linear correction; it is not the stronger inequality \(E<M^2/5\). The exceptional prime \(M+2=2^{k+1}+1\), when prime, has Fermat form. The theorem does not assert failure at every exceptional value.

## 2. Comparison with primary literature

| Primary source inspected | Relevant result and comparison |
| --- | --- |
| Douglas E. Iannucci, *On primitive weird numbers of the form* \(2^kpq\) (2015), [arXiv:1504.02761](https://arxiv.org/pdf/1504.02761), Sections 2–3, equation (6) | Provides the divisor-block identities and conjectures \(3E<(M+1)(M+2)\), the user's earlier result. No \(1/5\) refinement, \(E=O(M^{5/3})\) branch, or optimal cubic arithmetic coefficient was found in its theoretical sections. The elementary setup must be credited to this work. |
| Seppo Pajunen, *On Primitive Weird Numbers* (1980), pp. 162–166, [complete scanned article](https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf), Theorems 1–2 | Gives a characterization and sufficient arithmetic families. Rewriting its Theorem 2 with \(d=p-M\) shows that its displayed sufficient family satisfies \(E<q\). Thus it is not the new \(E\ge q\) estimate in different notation. No matching one-fifth theorem was found. |
| Giuseppe Melfi, *On the conditional infiniteness of primitive weird numbers*, J. Number Theory 147 (2015), 508–514, [author PDF](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content), DOI [10.1016/j.jnt.2014.07.024](https://doi.org/10.1016/j.jnt.2014.07.024) | Supplies the established conditional infinitude method. The endpoint and prime-gap improvements in this package should be described as refinements of this method, not a new unconditional infinitude argument. No matching abundance bound was located. |
| Amato–Hasler–Melfi–Parton, *Primitive weird numbers having more than three distinct prime factors*, Riv. Mat. Univ. Parma 7 (2016), 153–163, [publisher record](https://www.rivmat.unipr.it/vols/2016-7-1/amato-et-al.html), [author PDF](https://arxiv.org/pdf/1803.00324), Theorem 3.1 | Provides the general forbidden-subset-sum-interval construction. This is important prior art for the method and includes the user as a coauthor. Its stated sufficient criterion does not give the new universal necessary bounds. |
| Amato–Hasler–Melfi–Parton, *Primitive abundant and weird numbers with many prime factors*, J. Number Theory 201 (2019), 436–459, [author PDF](https://arxiv.org/pdf/1802.07178), DOI [10.1016/j.jnt.2019.02.027](https://doi.org/10.1016/j.jnt.2019.02.027) | Studies primitive-abundant enumeration and constructions with many prime factors. No explicitly matching one-fifth or subquadratic theorem was located in the complete paper. This is distinct from the preceding 2016 paper. |
| Max A. Alekseyev, *Computing bounded solutions to linear Diophantine equations with the sum of divisors*, [arXiv:2601.17832](https://arxiv.org/abs/2601.17832), v2, 15 October 2026 | Recent related computational work, including quasiperfect and almost-perfect equations. Its statements do not provide the bounds checked here. |

Two related global-abundancy developments must not be conflated with these fixed-form excess bounds. Larsen's primary manuscript, [*Sufficiently abundant numbers are pseudoperfect*](https://github.com/Larsen-Daniel/Erdos-318/blob/main/318.tex), addresses the absolute abundancy-threshold problem; the official [Erdős 825 record](https://www.erdosproblems.com/latex/825) records its affirmative solution. Kei Hisamoto's [arXiv:2607.25278](https://arxiv.org/abs/2607.25278), *On weird numbers with high abundancy index* (28 July 2026), also announces a sufficiently-large-abundancy result in its indexed primary abstract. **Hisamoto's full text was not retrievable**, so this report does not claim to have excluded detailed overlap with that unavailable text.

## 3. Current Left to Solve repository findings

| Record | Observed state and significance |
| --- | --- |
| [Issue #149404](https://github.com/lefttosolve2/open-math-agents/issues/149404) | Open; zero comments; last update 30 November, 10:31 UTC. No new mathematical review or matching result appeared in this issue during the research. It submits the earlier Iannucci proof for independent review and does not claim catalogue acceptance. |
| [PR #149992](https://github.com/lefttosolve2/open-math-agents/pull/149992) | Open and unmerged, as confirmed by a later direct metadata refresh. The official remote [GitHub Actions run 46405352138](https://github.com/lefttosolve2/open-math-agents/actions/runs/46405352138), job 141802142348, reports at 30 November, 11:05:20 UTC: “accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound”. This establishes remote checker acceptance of the submitted valuation-20 branch, beyond the local run mentioned in the PR body. It is distinct from merging into the catalogue or completing a global odd-weird exclusion. The issue/review timeline was empty when inspected. |
| [PR #156986](https://github.com/lefttosolve2/open-math-agents/pull/156986) | Created 30 November, 14:06 UTC; open when inspected. Shortens the existing Melfi conditional proof and uses the already-formalized sufficient inequality \(a(a+b)<X\). It does not state this package's endpoint \(a(a+b)<X+2b+2\), optimized gap constant, or abundance theorems. |
| [PR #77385](https://github.com/lefttosolve2/open-math-agents/pull/77385) and [PR #76321](https://github.com/lefttosolve2/open-math-agents/pull/76321) | Merged on 29 November, but their files are **conjecture statements**, not proofs of infinitude. Direct source inspection found `main := by sorry` in `statements/oeis-a275494.lean` and `statements/oeis-a275491.lean`. Their titles or prose must not be read as a solution of 470(ii). |

The existing [formal-conjectures 470 source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/470.lean) classifies the original parts as open research questions. Direct retrieval of the live Erdős 470 and some Left to Solve catalogue pages failed during this final pass; the current-state conclusions above therefore rely principally on the directly read repository records. The search found no demonstrated solution of either existence of odd weird numbers or unconditional infinitude of primitive weird numbers.

## 4. Reproducible search scope and claim limits

Primary documents were read directly; general web searches included the following exact strings, with the last batch having no date filter:

- `"weird numbers" "subquadratic"`; `"weird numbers" "5/3"`; `"weird numbers" "five-thirds"`.
- `"weird numbers" "one-fifth"`; `"weird numbers" "one fifth" abundance`; `"weird numbers" "M(M+5)"`.
- `"388697347592000" weird`; `"Iannucci" "abundance" bound`; `"Iannucci" "abundance" conjecture proof`; `"weird numbers" "abundance" "upper bound"`.

Within `lefttosolve2/open-math-agents`, issue, PR and default-branch code searches included `weird`, `Iannucci`, `Erdos470`, `subquadratic`, `"388697347592000"`, and the combined PR queries `weird subquadratic`, `weird "5/3"`, `weird "one-fifth"`, `weird "M(M+5)"`. The broad PR result set was capped at the latest 100; the narrower searches supplemented it. Numeric/punctuation searches returned some irrelevant matches and were not treated as mathematical evidence. Exact coefficient searches produced no matching research record. Repository discussion was checked through the two original issue/PR timelines and relevant newly found PRs, not an exhaustive crawl of every GitHub Discussion.

**Defensible novelty wording:** “We found no prior statement of these bounds in the primary sources and repository records inspected, as of 30 November 2026; independent prior-art review is requested.” Negative search results cannot establish absolute priority, and unpublished work, unindexed material, inaccessible full texts, and uncrawled discussions remain limitations.

## 5. Recommended publication hierarchy

1. Lead with the subsequently certified intrinsic bound \(E^2<2n-pq\) for actual weird \(2^kpq\), which has no excess-regime hypothesis, followed by the exact optimal cubic theorem for the divisor-block arithmetic model, its explicit extremizer, and the qualified actual-weird corollary. Present dyadic arithmetic sharpness with its explicit lack of an infinite primality assertion.
2. State the one-fifth actual-prime theorem and small-offset necessary conditions as the principal unconditional restrictions on actual weird \(2^kpq\).
3. Include the residue families and certified numerical example as supporting constructions; avoid any largest-known-number or absolute-first-example claim.
4. Present the improved Melfi criterion and the implication from eventual gaps \(<c\sqrt p\), for \(c>0\) and \(6c^2<1\), as a conditional refinement of known work.
5. Keep the valuation-18 primitive-abundant exclusion, the valuation-sensitive size bound below, and valuation-17 boundary analysis in a separate structural note. They refine the previous H4 branch. The subsequent cofactor classification supplies exact primitive-abundant structure and formal certificates; its odd-weird exclusion is already covered by Fang's stronger size-and-excess search region, as proved in Section 9.

All five items are progress related to Erdős 470. None supplies an odd weird number, excludes all odd weird numbers, or proves unconditionally that primitive weird numbers are infinite.

## 6. Addendum: valuation-sensitive cofactor bound

The subsequently completed `OddCofactorBound.lean` was independently read together with the imported `Admissible` definition and `cofactor_impossible` theorem. Its actual statement is: if \(n\) is odd and abundant, every proper divisor of \(n\) is deficient, \(n\) has at least six distinct prime factors, its largest prime factor has exponent at least two, and \(a=v_3(n)\ge18\), then
\[
n\ge2581174791714\cdot3^a.
\]
Consequently the same structural class with \(a\ge20\) is absent below \(9\cdot10^{21}\); the exact certified endpoint is \(2581174791714\cdot3^{20}=9000000000002799253314\).

This is a valid extraction of additional information from the exponent-18 certificate, without a new finite search. Writing \(n=3^am\), abundance and deficiency of \(n/3\) give
\[
4m<3\sigma(m),\qquad387420488\sigma(m)<516560652m
\]
for every \(a\ge18\). The existing certificate excludes the specified cofactor structure whenever \(m<2581174791714\). The original total-size hypothesis was needed only to derive that cofactor cap; it is not a hidden hypothesis of the new lower-bound theorem.

The source is this project's certified cofactor exclusion and its new formal corollary, not an asserted new general search through all odd numbers. Its primitive-abundant assertion is stronger structurally than an absence of weird numbers. Comparing its numerical endpoint only with Fang's global \(10^{21}\) bound would nevertheless be misleading: Fang's Theorem 1.2 also excludes odd weird numbers with \(n<10^{28}\) and excess below \(10^{14}\), and Section 9 shows that it covers the entire cofactor slice used here. Publish this as a useful structural consequence of the certificate, with no claim of a new odd-weird search range. Fang's primary source is [*Searching on the boundary of abundance for odd weird numbers*, arXiv:2207.12906](https://arxiv.org/pdf/2207.12906), Theorems 1.1–1.2.

## 7. Addendum: a certified boundary at valuation nineteen

The new `OddBoundary19.lean` and its exact statement/axiom audit subsequently passed. They certify
\[
N_3=8777178125762635070955=3^{19}\cdot5\cdot11\cdot61\cdot643\cdot1871^2
\]
as odd, primitive abundant, and pseudoperfect, with exactly six distinct prime factors and the largest repeated. Its excess is \(988298715690\), equal to the sum of the eight distinct proper divisors
\[
980807004045+7265237067+225053235+1406241+14823+243+33+3.
\]
The complementary proper-divisor set therefore sums to \(N_3\), proving that it is not weird. All proper divisors are certified deficient through the six maximal proper-divisor checks. The exported aggregate includes exact valuations \(v_3(N_3)=19\) and \(v_{1871}(N_3)=2\); a separate theorem gives \(10^{21}<N_3<9\cdot10^{21}\).

Thus the valuation threshold twenty in the preceding restricted \(9\cdot10^{21}\) absence statement cannot be lowered to nineteen. This is an additional structural boundary result, not an odd-weird example or a numerical-record claim. All six exported facts and five exact statement guards use only `propext`, `Classical.choice`, and `Quot.sound`.

## 8. Addendum: independent equality-classification review

The completed `OptimalEquality.lean` was independently reviewed without another compilation. Its `equality_iff` theorem retains every hypothesis of the arithmetic model, including \(E\ge q\), and proves that equality holds exactly at \((819,82,901,8119,72980)\). The negative-orbit and \(\ell\ge2\) cases have ratio below one. In the remaining case, equality must propagate through both monotonic upper comparisons. Their strict versions force \(d=B+1\) and \(B=t^2\), while the previously verified integer-family maximum forces \(t=9\). The affine strictness proof has nonnegative expansion coefficients and a strictly positive fifth-degree term, so no endpoint equality is lost. No mathematical or hypothesis gap was found.

The actual-number bridge explicitly uses Mathlib's `Nat.Weird`, ordinary primality/oddness assumptions, and integer-valued excess. Since the unique equality tuple requires \(p=901=17\cdot53\), it strengthens the actual-prime \(E\ge q\) branch to
\[
368484741360099 E^3<388697347592000 M^5.
\]
The exact statement guards and axiom audit were completed independently by the module's author, using only the three standard axioms. The reviewed comments correctly reserve optimality for the arithmetic model. Strictness on actual weird numbers alone neither establishes nor rules out the same coefficient as their supremum; no claim about that unresolved extremal question is made.

## 9. Important prior-art qualification: Fang covers the odd-weird cofactor slice

**Primary-source recheck, 30 November 2026, 17:55 UTC.** Fang defines abundance on page 1 as \(A(N)=\sigma(N)-2N\), exactly the excess used in this project. Theorem 1.2 on page 2 states that there is no odd weird number with \(N<10^{28}\) and \(A(N)<10^{14}\). This is substantially stronger, within its excess restriction, than the global \(10^{21}\) bound in Theorem 1.1.

The full valuation-17 cofactor slice considered by the new certificate lies inside that published search region. To see this without relying on finite enumeration, let \(n=3^a m\) be primitive abundant, with \(a\ge17\), \(3\nmid m\), and \(m<B=7743524375140\). Put \(S=\sigma(m)\) and \(\delta=3S-4m\). Abundance implies the positive integer inequality \(\delta\ge1\), while deficiency of the proper divisor \(n/3\) gives
\[
3^{a-1}\delta<S.
\]
Consequently
\[
E=\frac{3^a\delta-S}{2}<S,
\qquad n<3Sm.
\]
The same deficiency inequality with \(a\ge17\) yields
\[
129140162 S<172186884m.
\]
Combining it with \(m<B\), using exact rational arithmetic, gives
\[
S<\frac{666666666666701831880}{64570081}
 <10330000000000,
\]
and
\[
n<\frac{15487048750280816908059810994389600}{64570081}
 <240000000000000000000000000.
\]
Thus \(E<1.033\cdot10^{13}<10^{14}\) and \(n<2.4\cdot10^{26}<10^{28}\). This containment does not use the additional hypotheses about six prime factors or a repeated largest prime. In particular, neither removing an explicit total-size bound from the new cofactor corollary nor deriving the restricted \(27\cdot10^{21}\) exclusion opens an odd-weird region beyond Fang's Theorem 1.2.

The residual contribution should be described precisely: an exact classification of the three primitive-abundant exceptions in the stated structural slice, a sharp cofactor lower bound with its equality case, and independently checkable Lean certificates. The three displayed integers should not be called newly discovered primitive-abundant numbers without checking Fang's published data. Even if the classification is a new explicit extraction or formal certification of a previously enumerated region, it remains mathematically distinct from claiming a new odd-weird exclusion record.

A lightweight direct inspection of Fang's [published data repository](https://github.com/fwjmath/ows-data), its [README](https://github.com/fwjmath/ows-data/blob/main/README.md), and [search source](https://github.com/fwjmath/ows-data/blob/main/wobt-smart.cpp) was then completed. The exposed data consist of daily workunit archives: 183 archives in `data-1e21` and 344 in `data-1e28`, with no exposed table of primitive-abundant numbers or cofactors. The documented records contain search bounds, counters, checksums, a current factorization, and completion/recycle status. Source inspection of `check_weird()` and `end_output()` confirms that ordinary pseudoperfect candidates are counted but not individually output; factorization-printing debug calls are commented out. No bulk archive download was performed, and no claim is made that one of the three numbers appears literally in a checkpoint. This supports the cautious description “explicit classification and formal certification of a previously covered search slice,” rather than priority for the numerical examples themselves.


## 10. Subsequently certified intrinsic square-root bound

The new `SquareRootAbundance.lean` has now passed compilation and an exact statement/axiom audit in Lean 4.33.1. For every actual weird number \(n=2^kpq\), with \(k\ge1\) and odd primes \(p<q\), it proves
\[
(\sigma(n)-2n)^2<2n-pq<2n.
\]
Unlike the cubic theorem, this result has no hypothesis \(E\ge q\). The more general arithmetic statement is \(E^2<Mpq\) for every ordered block-free tuple described in Section 1, including the small-excess branch. No primality, parity, or dyadic assumption is used in that arithmetic statement. This is an intrinsic size bound for the indicated prime form, not a claim about all weird numbers.

The signed-orbit argument and both positive-polynomial comparisons were independently hand-reviewed. The main module's six declarations and three exact statement guards use only the three standard axioms. The separate `SquareRootExample.lean` and its audit additionally certify an actual primitive weird number with \(1.999<E^2/n<2\), connecting the explicit abundance value to its genuine divisor sum. This finite closeness does not prove asymptotic optimality among actual weird numbers. The separate `SquareRootSharpness.lean` and its eight exports plus two exact statement guards have now also passed: no rational coefficient below one works uniformly in the dyadic arithmetic model for either \(E^2/(Mpq)\) or \(E^2/((M+1)pq)\), even restricting to \(E\ge q\). This sharpness carries no prime-infinitude claim.

Focused primary-source comparison again inspected Iannucci's theoretical sections, Pajunen's two theorems, and the AHMP papers. No matching square-root abundance theorem was located. Additional exact searches included `"weird numbers" "sqrt(2n)"`, `"weird numbers" "square root" abundance bound`, `"primitive weird" "E^2"`, `"weird numbers" "abundance squared"`, and `"weird numbers" "2n-pq"`; the upstream PR search `weird "square root"` returned no records. These negative searches support submission for independent prior-art review, not an absolute priority assertion. The previously stated limitations concerning inaccessible full texts remain applicable. The full proof and precise search record are in `square-root-abundance.md`.


## 11. Subsequently certified core-sensitive unit cubic bound

`PrimeCoreAbundance.lean` and its exact statement/axiom audit have also passed. The mathematical argument was independently reviewed before compilation. In the arithmetic model, **retaining \(E\ge q\)**, a supercritical value \(E^3\ge M^5\) forces a proper divisor \(t\mid M\) with
\[
2\le t<M,\qquad t^3+t^2+t\le M,\qquad
M^2<(t(t+1))^3.
\]
Thus \(E^3<M^5\) whenever the core has no such divisor. In particular this applies when \(M\) is prime, a prime power, or \(x^3-1\) for an integer \(x\ge2\). The actual-weird bridges cover a Mersenne-prime core and binary exponents with \(3\mid k+1\), respectively. These are distinct from the earlier one-fifth and small-offset bounds.

The large-excess qualification is essential. The known weird number \(28279232=2^6\cdot131\cdot3373\) has prime core \(M=127\) and excess \(E=3272<3373\), but \(E^3>M^5\). This example occurs already in Pajunen's table and is included only to clarify scope. Neither the core-sensitive statement nor its arithmetic sharpness should be promoted to an unrestricted unit cubic bound on all weird numbers of the form.

`UnitConstantSharpness.lean` has independently passed its six-declaration, three-guard audit. It shows that no rational coefficient below one bounds \(E^3/M^5\) uniformly along the dyadic arithmetic family \(M=2^{3m}-1\). This makes the unit coefficient sharp for the cube-minus-one arithmetic restriction. The witness family does not consist of prime or prime-power cores and does not prove sharpness for those narrower core classes; it also does not establish actual-prime asymptotic sharpness.

Focused comparison found no matching near-cube-divisor obstruction or core-sensitive unit cubic theorem in the inspected primary sources. Additional queries were `"weird numbers" "Mersenne" "abundance"`, `"weird numbers" "cube" "abundance"`, `"weird" "prime power" "abundance" bound`, and `"weird numbers" "5/3" core`. The Mersenne-related construction records returned concern a prime factor in Kravitz's sufficient construction, not primality of the binary core in this necessary inequality. Direct retrieval of the OEIS wiki and A258333 remained blocked with HTTP 403; indexed excerpts were useful pointers but were not treated as an exhaustive review of those records. As throughout this report, the defensible claim is absence of a located prior statement within the documented review, pending independent review.
