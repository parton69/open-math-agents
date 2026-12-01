# A variable dyadic family for Erdős 470

Prepared for Maurizio Parton, 1 December 2026.

## Scope and current verification

This develops the already checked `DyadicGeneral.lean` construction into a
candidate reduction of `Erdos470.erdos_470.parts.ii.R3.H2`. The proposed branch
separates a purely arithmetic lemma from an explicit open question about two
prime polynomial values. It neither proves infinitude of primitive weird
numbers nor assumes that local admissibility proves that infinitude.

The arithmetic construction in the restored research archive was previously
checked in Lean. The new natural-number interface, catalogue reduction, and
Lucas example are new development sources; their new build status is recorded
in a separate validation report, rather than inferred from the old builds.

## 1. The family and its residue certificate

Let integers x,c satisfy

    c >= 3,  c^3-c+3 <= x.

Define

    M = x^3-1,
    d = x^2-(c+1)x+c^3+c^2-c+1,
    P = M+d = x^3+x^2-(c+1)x+c^3+c^2-c,
    Q = (x+c)(P+1)+1,
    E = M(P+1)-dQ.

As a polynomial in c,

    Q = c^4+(x+1)c^3-c^2+(x^3-2x+1)c
        +x^4+x^3-x^2+x+1.

Put t=x+c and r=x+c-c^3-2. The hypotheses imply x>=27,
1<=r<t. Two exact polynomial identities are

    M = t(d+r)+r+1,
    d-(t+1)r-1 = (c^3-3c)x+c^4+2c^3+2 > 0.

They imply 2<=d<M. Define e=d-(t+1)r-1 and A=r(t+1)+1. Then

    E+e = AP,
    E-rQ = (r+1)P-d+1 > 0,
    E < (r+1)Q.

In particular P<Q and E>=Q. Suppose E=a+bP+jQ for nonnegative integers
a,b,j, with a<=M. The upper bound on E forces j<=r. Since Q is t+1 modulo P,

    P divides a+e+j(t+1).

But this integer is strictly positive and at most

    M+e+r(t+1) = M+d-1 = P-1,

a contradiction. This even excludes all nonnegative b,j, not merely those
bounded by M. It supplies the divisor-block obstruction required by the
catalogue's parent target.

For x=2^m and prime P,Q, set k=3m-1. Then M=2^(k+1)-1, so the existing
residue construction proves that

    n = 2^(3m-1) P Q

is primitive weird. There is no assumption on the parity of m. Because x is
even, P is congruent to c modulo 2; admissible even c give even P>2 and hence
cannot yield a prime pair. Omitting even c in the finite scan is exhaustive.

## 2. A genuine two-child reduction

The development candidate is

    Erdos470.erdos_470.parts.ii.R3.H2.R2.lean.

H1 is the arithmetic statement above, expressed over natural numbers. The
equation

    p+(c+1)x+c = x^3+x^2+c^3+c^2

specifies P without a truncated natural-number subtraction. Similarly,
c^3+3<=x+c expresses the admissibility bound without subtraction. The
conclusion explicitly includes positive abundance, E>=q, and all required
subset-sum gaps. H1 has no prime or dyadic-power hypotheses.

H2 asks for simultaneous prime values P_(2^m)(c), Q_(2^m)(c), in the finite
window c>=3, c^3-c+3<=2^m, at arbitrarily large m. It contains no weirdness,
abundance or subset-sum predicates. Its remaining difficulty is arithmetic
distribution of prime values.

The main implication takes k=3m-1 and uses 2^(k+1)=(2^m)^3. This is a
proper specialization of the general block-free existence question, not a
restatement of that question under a new name. The exact R2 PR search made
on 1 December 2026 returned zero results, with `incomplete_results=false`.
The branch must still be checked for collisions immediately before publication.

## 3. Irreducibility of both polynomial factors

Fix a positive integer x. Translating c=u-x-1 transforms P into

    F_x(u) = u^3-(3x+2)u^2+3x(x+1)u+1.

Any rational root of this monic integer cubic must be an integer dividing 1.
Neither possibility occurs:

    F_x(1) = 3x^2 > 0,
    F_x(-1) = -3x^2-6x-2 < 0.

Thus P_x is irreducible over Q for every positive integer x.

For x even, Q reduces modulo 2 to

    c^4+c^3+c^2+c+1 = Phi_5(c).

This quartic has no root in F_2. The only monic irreducible quadratic over F_2
is c^2+c+1, and its remainder is c+1, so that quadratic does not divide it.
Therefore the quartic is irreducible over F_2 and the monic Q_x is irreducible
over Q. The two irreducibles have different degrees, so they are relatively
prime over Q.

These are complete elementary paper proofs. No assertion that these two
irreducibility results were checked in Lean should be made until separate
Lean proofs are added and compiled.

## 4. Local admissibility, uniformly in the dyadic exponent

For each fixed m>=1, the product P_(2^m)(c) Q_(2^m)(c) has no fixed prime
divisor as c varies through the integers.

For primes ell>=11 the product is monic of degree 7 modulo ell and has at
most seven roots, leaving a nonzero value. The small primes are handled by

    c = 63 mod 210   if m is odd,
    c = 133 mod 210  if m is even.

Both choices are odd, are 3 modulo 5 and 0 modulo 7. Modulo 3 they are 0
for odd m and 1 for even m. The resulting nonzero values are:

| Prime | x residue | c residue | P residue | Q residue |
|---|---:|---:|---:|---:|
| 2 | 0 | 1 | 1 | 1 |
| 3 | -1 | 0 | 1 | 2 |
| 3 | 1 | 1 | 1 | 2 |
| 5 | 1 | 3 | 1 | 4 |
| 5 | 2 | 3 | 2 | 1 |
| 5 | 3 | 3 | 2 | 4 |
| 5 | 4 | 3 | 2 | 2 |
| 7 | 1 | 0 | 1 | 3 |
| 7 | 2 | 0 | 3 | 2 |
| 7 | 4 | 0 | 6 | 1 |

For 7, the dyadic residues are exactly 1,2,4. The table therefore covers all
possibilities. A direct exact-integer check for m=1,...,12 also verifies the
periodic CRT assertion; the table supplies the general argument.

The statement concerns polynomials on all integer c. It does not assert
that the displayed least CRT representative belongs to each small admissible
window. All sufficiently large windows do contain such representatives.

## 5. Why the prime-value hypothesis remains open

The allowable c range has length of order x^(1/3), while P is of order x^3
and Q of order x^4. A naive prime-pair heuristic gives roughly

    constant * x^(1/3) / (12 (log x)^2)

pairs per scale, subject to varying local factors. This tends to infinity.
It motivates retaining variable c: for any one fixed c, the corresponding
dyadic prime-pair heuristic instead has a summable 1/m^2 scale.

Neither calculation is a theorem. Schinzel's hypothesis for each fixed x
only speaks about c tending to infinity with x fixed. It gives no uniform
information in the moving finite interval c<=approximately x^(1/3).
Consequently one must not identify H2 with ordinary Schinzel H or claim it
follows from it without an additional uniform statement.

This is a distinct possible research route, not a claimed reduction to an
established prime-distribution theorem stronger than existing routes.

## 6. Comparison with prior constructions

Pajunen's Theorem 2 uses B=2^(alpha+1), p=B+u,
1<=i<=u, and q>=(Bp-i)/(u+2). Its excess satisfies

    E-q = (B-1)(p+1)-(u+2)q
        <= B-1-p+i = i-u-1 < 0.

Our E>=Q regime is therefore outside that sufficient family. This comparison
does not exclude overlaps with other results or with Pajunen's general
necessary-and-sufficient criterion.

The merged Koa Okano R3.H2.R1 route uses p=2B-a, q=2B+b and
a=b+4+2u<B, so q<3B. Here x>=27, P>B=x^3 and Q=(x+c)(P+1)+1>3B.
The two prime-pair configurations are disjoint.

Iannucci's divisor-block setup remains the foundation for the arithmetic
certificate. His explicit large-example construction in section 4 fixes
E=2^(k+1), a small-excess regime. No claim is made to have exhaustively
excluded all earlier parametrizations of the present family.

Primary sources examined:

- S. Pajunen, *On Primitive Weird Numbers*, 1980, pp. 162-166, Theorem 2
  on p. 163; scanned primary article:
  https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf
- D. E. Iannucci, *On Primitive Weird Numbers of the Form 2^k pq*, 2015,
  sections 2-4: https://arxiv.org/pdf/1504.02761
- Current catalogue parent:
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos470.erdos_470.parts.ii.R3.lean
- Current sibling:
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos470.erdos_470.parts.ii.R3.H2.R1.lean

Focused exact searches for the new example's two factors and for the displayed
polynomial pattern returned no matching publication. Such negative searches
are only a bounded prior-art check, not a priority certificate.

## 7. Finite computation and a new fully checkable example

The reproducible script `scan_variable_c.py` examined all admissible odd c for
5<=m<=60: 2,541,331 values, with 641 simultaneous prime or probable-prime pairs
on 35 scales. It used exact integer range and residue checks and a small-prime
sieve, followed by SymPy 1.14.0 `isprime`. Above 2^64 the latter is explicitly
treated as a probable-prime test. The complete scan took approximately 25.4
seconds in this environment. It is not a Lean certificate or an infinitude
proof.

One genuinely variable example is m=24,c=157, giving

    p = 4722366764341975018609,
    q = 79228908648168414443901911531,
    E = 1022645456294093390771256056134800616,
    n = 2^71 p q
      = 883431904716378124302675129983825423632672625727386553444533114232635392.

For this pair, probable-prime testing was replaced by a full recursive Lucas
certificate: 28 nodes, 12 Lucas steps and deterministic trial-division leaves
at most 1000. `verify_lucas.py` independently checks the JSON certificate using
only Python's standard-library exact integers. The full n-1 factorizations
and modular-order witnesses have passed all these exact checks. The generated
Lean source `VariableCPrimes.lean` uses `lucas_primality` and
`reduce_mod_char`; it still requires its recorded kernel check.

This example tests the variable family and its formal interface. It is not
presented as a new size record or a first discovery of the integer.

## Publication boundary

Before a catalogue PR: compile the exact reduction against the current parent,
run the unchanged official checker, refresh the target slot and collision
search, and preserve the source hashes and resulting verdict. Only after that
parent reduction merges may an H1 child proof be submitted. The general
irreducibility and admissibility facts, exploration data, and example belong
to the accompanying research package; no artificial catalogue children are
introduced solely to give them a destination.
