# Exact minimum of the three-free cofactor

Write sigma(n) for the sum of all positive divisors, v3(n) for the exponent of 3
in n, and omega(n) for the number of distinct prime factors. In this note,
primitive abundant means

    sigma(n) > 2n, and sigma(d) < 2d for every proper divisor d of n.

## The theorem

Suppose n is odd and primitive abundant, omega(n)>=6, and v3(n)>=15. Suppose
there is a prime q such that every prime factor of n is at most q and q occurs
with exponent at least 2. Then

    n / 3^v3(n) >= 162668858035.

The bound is attained, and its primitive abundant representative is unique:

    n / 3^v3(n) = 162668858035
        if and only if
    n = 7002360947221253235
      = 3^16 * 5 * 17 * 23 * 257 * 569^2.

The equality equivalence actually holds for every primitive abundant n; the
additional structural hypotheses are needed for the lower bound. Combining
the lower bound and the example gives the exact `IsLeast` theorem in Lean.

The equality example is pseudoperfect. Consequently, a weird n satisfying all
of the structural hypotheses and the primitive-abundant predicate has the
strict inequality

    n / 3^v3(n) > 162668858035.

The theorem applies to the repeated-largest-prime branch of the odd-weird
reduction tree. It makes no claim about branches where the largest prime occurs
only once or where the primitive-abundant predicate is absent.

## Both forms of sharpness

For the equality example, the checked divisor sum is

    sigma(n) = 14004722102562184896,
    sigma(n)-2n = 208119678426.

The following distinct proper divisors sum to that excess:

    198602985591, 9424043253, 90810693, 1769445,
    65535, 3855, 51, 3.

Taking their complement in the proper divisors gives a subset summing to n.
Primitiveness is checked by proving that n/p is deficient for each of its six
prime factors, then using monotonicity of the abundancy index under divisibility.

The exponent threshold 15 cannot be replaced by 14. The checked counterexample is

    n14 = 574093207482232815
        = 3^14 * 5 * 13 * 43 * 157 * 523^2,
    n14 / 3^14 = 120028628135 < 162668858035.

It is odd, primitive abundant, has six distinct prime factors and a repeated
largest prime. It is also pseudoperfect: sigma(n14)-2*n14=2181014082, represented
by the proper divisors 2065502205, 114259815, 1231665, 20397. Thus both witnesses meet
the full structural predicates, rather than only satisfying numerical
inequalities.

## Reduction to a narrow rational window

Put a=v3(n), m=n/3^a, and s=sigma(m). Multiplicativity and abundance give

    4m < 3s.

Primitiveness implies that n/3 is deficient. Because a>=15, this gives

    (3^15-1)s < 4*3^14*m,
    14348906*s < 19131876*m.

If the desired lower bound fails, the cofactor therefore satisfies

    0 < m < 162668858035,
    4m < 3s,
    14348906*s < 19131876*m.

Removing the full power of 3 leaves at least five distinct odd prime factors.
The largest one remains repeated. The certificate proves that no cofactor with
these properties lies in the displayed window.

The search uses exact product bounds, upper and lower bounds for the abundancy
index of the remaining factors, exponent splitting, prime splitting and
interval jumps justified by monotonicity. The generic logical soundness of
these rules is proved in `Core.lean`. Five root searches cover 5 through 9 distinct
cofactor primes; a lower bound for the product of 10 increasing odd factors,
with the last repeated, excludes all larger factor counts. The resulting
certificate contains 37,581 search states and 209 compositional chunks, divided
into 27 source modules solely to bound elaborator memory.

No finite bound on n is assumed. The finite computation concerns the cofactor
m, while the geometric-series argument covers every exponent a>=15.

## Unique representative

Two primitive abundant integers of the form 3^a*m and 3^b*m must coincide. One is
a divisor of the other; a proper abundant divisor would contradict
primitiveness. Applying this elementary fact to the verified equality example
proves uniqueness without any further enumeration.

## Relation to prior work and novelty scope

Fang's 2022 paper proves the absence of odd weird numbers below 10^21 and below
10^28 when the abundance is less than 10^14. Those known computational results
already cover the displayed numerical witnesses as odd-weird candidates. This
package contributes a kernel-checked structural cofactor minimum, an unbounded
quantifier over n, a unique equality representative, and a sharp exponent
threshold. These statements should be distinguished from a new global
odd-weird search record.

Focused exact-number and related-term searches on 2026-11-30 did not identify
this exact cofactor-minimum statement in indexed literature. That observation
is not an exhaustive novelty certification. The numerical witnesses may occur
in earlier exhaustive PAN data. Any research-paper claim of a new mathematical
theorem should be qualified pending a fuller comparison with those datasets.

Primary references relevant to the comparison:

* W. Fang, *Searching on the boundary of abundance for odd weird numbers* (2022),
  https://arxiv.org/abs/2207.12906.
* G. Amato, M. F. Hasler, G. Melfi and M. Parton, *Primitive abundant and weird numbers
  with many prime factors*, Journal of Number Theory (2019), author manuscript:
  https://www.sci.unich.it/~amato/papers/jnt2019.pdf.
* Existing formal research archive, commit 1b336a16f104e26ce73e92331e618413c7c11a27:
  https://github.com/parton69/open-math-agents/tree/1b336a16f104e26ce73e92331e618413c7c11a27/research/weird470-refinements.

The source files retain the provenance of the generic formal lemmas. Python
provides certificates and witnesses; Lean's kernel validates every theorem.
