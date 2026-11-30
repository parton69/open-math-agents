# Weird-number literature and novelty notes — 30 November 2026

## Status and primary sources

- Erdős 470 remains open in the current problem catalogue: existence of odd weird numbers and unconditional infinitude of primitive weird numbers. The catalogue cites the original Benkoski–Erdős paper, Melfi's conditional infinitude theorem, Fang's computational exclusion below 10^21 and the Liddy–Riedl restriction of at least six distinct primes. https://www.erdosproblems.com/470 . Distinguish the conjecture from a formalization of an already proved conditional result.
- Benkoski–Erdős, *On Weird and Pseudoperfect Numbers*, Math. Comp. 28 (1974), 617–623. Primary PDF https://www.renyi.hu/~p_erdos/1974-24.pdf . Positive density and primitive-number questions; this is the classical source, not a later solution of 470.
- Seppo Pajunen, *On Primitive Weird Numbers*, in *A Collection of Manuscripts Related to the Fibonacci Sequence* (1980), 162–166. Primary scanned article recovered at http://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf . Theorem 1 gives an exact characterization of primitive weird 2^alpha p q through the abundance inequalities and the absence of an appropriate subset sum; Theorem 2 gives sufficient arithmetic families. No one-fifth universal abundance estimate is stated.
- Douglas E. Iannucci, *On primitive weird numbers of the form 2^k p q* (2015), arXiv:1504.02761, https://arxiv.org/pdf/1504.02761 . With M=2^(k+1)-1, equations (3)–(5) prove M<E<M(M+1), M<p<2M and 4|E. Equation (6) explicitly conjectures E<(M+1)(M+2)/3. This is exactly the earlier Parton formalized result. No subsequent published proof of the same estimate was located in targeted searches, apart from the user's current contribution.
- Giuseppe Melfi, *On the conditional infiniteness of primitive weird numbers*, J. Number Theory 147 (2015), 508–514, DOI 10.1016/j.jnt.2014.07.024. Full primary author PDF: https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content . Theorem 1 assumes X=2^(k+2), primes p=X-a and q=X+b with positive odd a,b and b+3<a<sqrt(X/8), and proves primitive weirdness. The paper derives infinitude from eventual prime gaps <0.1 sqrt(p), and explicitly notes the unproved gap hypothesis. Its final gap calculation is stronger than its convenient sufficient bound.
- Amato, Hasler, Melfi, Parton, *Primitive weird numbers having more than three distinct prime factors*, Riv. Mat. Univ. Parma 7 (2016), 153–163. Publisher record https://www.rivmat.unipr.it/vols/2016-7-1/amato-et-al.html and author PDF https://arxiv.org/pdf/1803.00324 . Theorem 3.1 constructs primitive weird numbers from a deficient core by locating the abundance in a forbidden subset-sum interval. This already supplies the general mechanism used to sharpen Melfi's special case. Cite the 2016 publication even though the arXiv upload is from 2018. The user is a coauthor.
- Amato, Hasler, Melfi, Parton, *Primitive abundant and weird numbers with many prime factors*, J. Number Theory 201 (2019), 436–459, DOI 10.1016/j.jnt.2019.02.027; https://arxiv.org/pdf/1802.07178 . Enumerates primitive abundant numbers with bounded total prime-factor count and gives large primitive weird constructions. Includes restrictions on repeated odd primes and a 14,712-digit example with 16 distinct primes. This is a different paper from the preceding 2016 one.
- Wenjie Fang, *Searching on the boundary of abundance for odd weird numbers* (2022), https://arxiv.org/pdf/2207.12906 . Theorem 1.1 excludes odd weird n<10^21; Theorem 1.2 excludes n<10^28 with abundance <10^14. Computations ran through yoyo@home in 2013–2015. These searches are established prior art, not fresh numerical results from the present project.
- Jacob Liddy (Jeffrey Riedl research sponsor), *An algorithm to determine all odd primitive abundant numbers with d prime divisors* (2018), institutional source https://ideaexchange.uakron.edu/honors_research_projects/728/ . The abstract states the six-distinct-prime lower bound for odd weird numbers. Full institutional PDF returned 403; no claim to have read its full proof.
- Max A. Alekseyev, *Computing bounded solutions to linear Diophantine equations with the sum of divisors*, https://arxiv.org/pdf/2601.17832 , version 2 dated 15 October 2026. Computes bounded solutions to a sigma(n)=bn+c, with prime-wheel pruning and SageMath MapReduce. Section 5.1 gives no odd almost-perfect number except 1 below 10^90 and no quasiperfect number below 10^90; the general almost-perfect non-power-of-two bound is 10^45. These are not new lower bounds for arbitrary odd weird numbers. Code https://github.com/maxale/multiplicative_functions .
- Related Erdős 825 is now marked proved by Larsen at https://www.erdosproblems.com/825 . The stated stronger theorem says that for every epsilon>0, sufficiently rough n with sigma(n)>(2+epsilon)n is pseudoperfect. A bounded global abundancy consequence follows. Do not describe bounded abundancy of all weird numbers as still open. The primary manuscript was subsequently recovered as TeX at https://github.com/Larsen-Daniel/Erdos-318/blob/main/318.tex; the statements and reduction to the absolute-C corollary were read directly. Its analytic proof has not been independently audited here.

## Existing Left to Solve proof relevant to novelty

Current upstream `proofs/Erdos470.erdos_470.variants.prime_gap_imp_inf_prim_weird.lean` credits @biondadave. Its theorem `OMAMelfiGap.melfi` already proves the sufficient condition a(a+b)<X rather than Melfi's conservative a^2<X/8. Its global prime-gap premise is still coefficient 1/10. The new work must credit this stronger formal arithmetic statement rather than claim it as new.

## Endpoint refinement derived in this work

Let X=2^(k+2), a,b positive odd integers, a>=b+4, and p=X-a, q=X+b primes. Put M=X/2-1 and j=(a-b-4)/2. The abundance satisfies

E=(X/2)(a-b-3)+(a-1)(b+1).

Direct algebra gives E>jq+M and

E<(j+1)p  iff  a(a+b)<X+2b+2.

Under this endpoint condition p>M, E<pq, and any divisor subset summing to E would have the form r+sp+tq with 0<=r<=M. If s+t<=j its sum is <=M+jq<E; if s+t>=j+1 it is >=(j+1)p>E. Every proper divisor of 2^k p q is deficient under the same size conditions, proving primitive weirdness.

This strictly enlarges the accepted a(a+b)<X criterion. For example (k,a,b)=(11,69,51) yields p=8123, q=8243 and n=137129756672. Here a(a+b)=8280 is not below X=8192, but is below X+2b+2=8296; E=64976 lies between 61796 and 64984. This is a new coverage example for the criterion, not a claim that the weird number itself is newly discovered.

The criterion is an explicit sharpened corollary of the existing Melfi/Amato et al. gap argument, not an independent construction method. Targeted exact-formula searches located no earlier explicit statement, but cannot establish absolute novelty.

## Improved conditional prime-gap coefficient

If all sufficiently large consecutive prime gaps satisfy g(p)<(2/5)sqrt(p), then infinitely many primitive weird numbers follow already from @biondadave's a(a+b)<X criterion.

Choose L=2^j large, X=256L^2 and Y=X-13L. There are primes q=X+b and r=Y+t with 5b<32L and 5t<32L. Let a=13L-t and k=2j+6. Then b+3<a once L>=16. Moreover a<=13L and 5(a+b)<97L, whence 5a(a+b)<1261L^2<1280L^2=5X. Thus 2^k r q is primitive weird and grows unboundedly with j.

More generally, for every fixed c with 0<c<1/sqrt(6), choose d such that 2c<d and d(d+c)<1. Primes just above X and X-d sqrt(X) give b<c sqrt(X), a between (d-c)sqrt(X) and d sqrt(X), satisfying the same criterion for large X. This proves the mathematical implication for all such c. The full real-parameter generalization and the simpler rational 2/5 theorem both compiled successfully in Lean 4.33.1 with autoImplicit=false and relaxedAutoImplicit=false.

The coefficient 1/sqrt(6) is the natural limit of this two-interval worst-case argument: the lower interval must lie more than 2c sqrt(X) from X, while the upper bound becomes d(d+c)<1, so the limiting condition is 6c^2<1. This does not prove that 1/sqrt(6) is an optimal constant for the actual number-theoretic problem or for all constructions.

Focused searches for the constants 2/5, 1/sqrt(6), and the exact endpoint formula together with weird/primitive/Melfi found no explicit prior statement. Treat the contribution as a quantitative optimization of a known conditional theorem; neither its prime-gap hypothesis nor unconditional infinitude is proved.

## Verified one-fifth abundance refinement

The verified theorem `ImprovedAbundance.weird_abundance_nonfermat` proves 5E<M(M+5) for weird 2^k p q with p!=M+2. The exception is p=2^(k+1)+1, a Fermat-type prime. Focused searches, Iannucci's exact statement, Pajunen's theorem statements, and the Melfi and Amato–Hasler–Melfi–Parton papers did not reveal this bound. It looks substantially stronger than Iannucci away from that explicit exceptional prime, and the complete source and exact-statement axiom audit are included in this package.

## Current prime-gap background correction

A current-source check found Runbo Li, *The number of primes in short intervals and numerical calculations for Harman's sieve*, arXiv:2308.04458v8, revised 16 October 2025, https://arxiv.org/pdf/2308.04458 . Theorem 1 states that [x-x^0.52,x] contains a prime for all sufficiently large x. The Tao–Trudgian–Yang analytic-number-theory exponent database blueprint dated 29 November 2026, https://teorth.github.io/expdb/blueprint.pdf , records maximal prime gap exponent 0.52. Consequently, do not describe the older BHP exponent 0.525 as the latest bound. This research improves a coefficient within the still-conditional square-root regime; a 0.52 exponent still does not imply it. Only the stated result and its current database standing were read, not the complete 44-page analytic proof independently audited.


## Subquadratic abundance and the residue construction

The parallel branch proves a dichotomy for the same class of weird numbers: either E<q and (p-M+1)E<M(p+1), or E>=q and E^3<64M^5. Targeted searches for weird-number abundance, subquadratic bounds, and exponent 5/3 found no relevant prior theorem in the examined sources. This is a literature-search conclusion, not a proof of absolute novelty.

The proposed residue construction has parameters 1<=r<t, M=t(d+r)+r+1, d>(t+1)r+1, p=M+d and q=tp+t+1, with p,q prime and M=2^(k+1)-1. Its E>=q behavior separates it from two classical sufficient constructions:

1. In Pajunen (1980), Theorem 2, write x=d-1 and dq=Tp-i, with 1<=i<=d-1. The lower q bound implies q>=(M-T+1)p. Hence E=M(p+1)-dq=(M-T)p+M+i <= q-p+M+i = q-d+i < q. Thus every member of that old sufficient family has E<q.
2. AHMP (2016), Theorem 3.1, with deficient core 2^k and only the two primes p,q, uses h*=floor((p-M)/(q-p)). In the new family q-p=(t-1)p+t+1>d, so h*=0 and its allowed interval is only (M,p); the new E>=q lies outside it. The theorem's abstract subset-sum mechanism remains related, but this is not a direct reparametrization of its stated sufficient criterion.

For the relaxed arithmetic model, the extremal family M=t^3+t^2+t, p=M+t^2+1, q=tp+t+1, E=t^2p-1 has E of order M^(5/3). It does NOT establish sharpness for actual numbers with binary core: M+1=(t+1)(t^2+1) can be a power of two for positive integer t only at t=1. Any claim of exponent optimality must explicitly remain in the relaxed arithmetic model.

Pajunen's full five-page article contains no explicit classification of the p=M+4 case and no one-fifth abundance bound. Iannucci's theoretical sections likewise stop at the one-third conjecture and the E=M+1 construction. His paper also appeared in IOSR Journal of Mathematics 11(3), Version III (May–June 2015), 86–130, DOI 10.9790/5728-113386130; journal PDF https://www.iosrjournals.org/iosr-jm/papers/Vol11-issue3/Version-3/K0113386130.pdf .


## Additional 2026 global-abundancy sources

A final search located Kei Hisamoto, *On weird numbers with high abundancy index*, arXiv:2607.25278, submitted 28 July 2026: https://arxiv.org/abs/2607.25278 . Its abstract claims a sufficiently large global abundancy threshold forcing pseudoperfectness. The primary arXiv record is indexed, but the full PDF/HTML was not retrievable in this environment; no claim is made to have inspected its proof or its detailed scope. The title is also independently listed by the author's university in the 13 February 2026 mathematics master's thesis presentation schedule: https://www.math.titech.ac.jp/top/~jimu/keiji/master_R7_260213.pdf .

Larsen's primary manuscript was subsequently recovered in full TeX through GitHub: https://github.com/Larsen-Daniel/Erdos-318/blob/main/318.tex , blob SHA cd637e298b2340a82becbe78a04684d67db873b9. Title: *Sufficiently abundant numbers are pseudoperfect*. It proves the L-rough threshold 2+epsilon theorem by a weighted random divisor selection/circle method argument, and an absolute-C corollary by separating small prime factors. It also applies the method to the square-reciprocal partition question in Erdős 318. The theorem statements and reduction to the absolute-C corollary were read directly; this was not an independent complete audit of the analytic proof. This supersedes the earlier note that only the catalogue status was available for #825.


## Extended residue parameter z and known examples

The residue construction extends to any integers r,z>=1 with r+z<=t, M=td+(t+1)r+z and d>(t+1)r+z, with p=M+d and q=tp+t+1 prime. Put i=(t+1)r+z and e=d-i. Then E+e=ip, e>0, and E<(r+1)q. For every 0<=b<=r the residue (E-bq) mod p is M+i-b(t+1), which lies in [M+z,M+i] inside (M,p). This directly reuses the general residue certificate. It is a parameter extension of the same method, not a separate independent idea.

The file ResidueFamily.lean in the prior_iannucci project compiles with both implicit-variable options disabled and proves the primitive-weird conclusion. For k=9,t=4,r=1,z=2,d=254, p=1277,q=5113, E=8692 and n=3343002112. This number is explicitly listed in Iannucci (2015), Table 2 (arXiv PDF page8); it only demonstrates coverage beyond z=1. The endpoint-refinement example k=11,p=8123,q=8243 is likewise explicitly present in Iannucci Table7 (arXiv PDF page12).

The further small-offset necessary condition d(d-2)<=M forcing E<q and (d+1)E<M(M+d+1) was not located in Pajunen, Iannucci, Melfi or the two AHMP papers. Their sufficient constructions do not state this necessary window for all weird 2^kpq. The equivalent window is (p-2^(k+1))^2<=2^(k+1).


## Dyadic arithmetic sharpness and an actual certified example

A later construction removes the earlier obstruction that the extremal arithmetic core was not dyadic. Let x=2^m, t=x+3, r=x-26, d=x^2-4x+34, and M=x^3-1=2^(3m)-1. Then M=t(d+r)+r+1 and e=d-(t+1)r-1=18x+137>0. For x>=32 the earlier residue certificate applies. It has

p=x^3+x^2-4x+33,
q=x^4+4x^3-x^2+22x+103,
E=x^5-21x^4-129x^3+18x^2-332x-3536.

For x>=64, Lean proves x^5<2E and E<x^5, and hence M^5<8E^3. Combined with the universal arithmetic upper bound, this certifies the optimal exponent 5/3 in the block-free arithmetic model even when M is genuinely 2^(3m)-1. It still does NOT prove optimality along an infinite sequence of actual weird numbers: p and q need not be prime for infinitely many m. In fact the naive heuristic for a fixed exponential pair of polynomial values has probabilities of order 1/m^2, a convergent sum; it should not be advertised as an infinitude route by itself.

Both displayed polynomials are irreducible in Z[x] under symbolic factorization. When m is even, q is divisible by3. Screening odd m=5,7,...,101 found one simultaneous probable-prime pair at m=17. This pair was then fully certified in Lean by Lucas primality certificates, so its final status is proved prime, not merely probable:

p=2251816993030177,
q=295156912361430581351,
n=2^50*p*q=748317383223732898679700898642448278997389958709248,
E=38679427831177500409983536.

The ratio E/x^5 is approximately0.9998397752. Factorizations used in the certificates are p-1=2^5*3^7*11*13^2*331*52291 and q-1=2*5^2*7^3*23*107*971*7202080819; the last large prime is certified through 7202080819-1=2*3^4*71*626159. Lucas witnesses are5,7,2 respectively. Fast modular exponentiation uses Mathlib's reduce_mod_char; all proof terms are kernel checked. The combined audit at /workspace/scratch/4163180ef221/DyadicAudit.lean succeeded; its captured log shows only propext, Classical.choice and Quot.sound (the exact excess evaluation needs only propext).

Exact web searches for p, q, and n found no prior listing, but this is not a proof that the numerical example was never found before. Claim a certified example of the new family, without a new-record or absolute novelty assertion.

A further variable parameter c gives t=x+c, r=x+c-c^3-2, d=x^2-(c+1)x+c^3+c^2-c+1, again M=x^3-1=t(d+r)+r+1. The residual deficit is e=(c^3-3c)x+c^4+2c^3+2>0 for c>=3 and x>=c^3-c+3. This supplies more candidate pairs. DyadicGeneral.lean compiled successfully, proving both the arithmetic certificate and the dyadic primitive-weird theorem with explicit primality hypotheses. For even x, odd c is necessary for the first factor to be odd.
