# Odd primitive abundant numbers with a large power of three: finite cofactor classification

Prepared for Maurizio Parton, 30 November 2026. This note accompanies the new `OddValuation17` modules and the independent `OddBoundary17` and `OddBoundary19` examples. The completed A18 proof and the existing Left to Solve H4 submission are unchanged.

## Verification status

**Completed:** all 201 new proof/audit modules passed Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, including all 193 certificate modules, the unconditional classification theorems, the unbounded cofactor results and the primitive-weird bridge. Two audits checked 44 declarations and nine exact-statement guards. Every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`; no classifier hypothesis remains in the public results. The three boundary examples and the earlier A18 exclusion are separately checked dependencies.

The sum of successful per-module verification times was 2,242.06 seconds, including 2,214.04 seconds for the finite certificates. Peak child RSS was 6,096,128 KiB (approximately 5.81 GiB). Only one Lean process at a time was used for this certificate chain. The original 4,500 MB resource failure was resolved by checking the identical Certificate034 source at a 7,000 MB cap; completed modules were retained. Full machine-readable results are in `odd17_modular_build_stats.json` and `odd17_verification_summary.json`.

## Scope and exact hypotheses

Write $a=v_3(n)$ and $m=n/3^a$. The structural class considered here consists of positive integers satisfying all of the following:

- $n$ is odd and abundant, so $\sigma(n)>2n$.
- Every proper divisor of $n$ is deficient: $\sigma(d)<2d$ for every $d\mid n$, $d<n$.
- $n$ has at least six distinct prime factors.
- The largest prime factor $q$ occurs with exponent at least two.
- $a\ge17$.

The strict deficiency condition is the precise formal meaning of “primitive abundant” in this note. It is an explicit hypothesis throughout. In particular, none of the results automatically applies to an arbitrary odd weird number by passing to a minimal abundant divisor: that operation can remove prime factors, the repetition of the largest prime, or part of the power of three.

The search cap is

$$B=7743524375140=\left\lceil\frac{10^{21}}{3^{17}}\right\rceil.$$

The complete structural classification under the additional condition $m<B$ is

| Value | Factorization | $a$ | Three-free cofactor $m$ |
|---|---|---:|---:|
| $N_1=588559703517797997645$ | $3^{17}\cdot5\cdot11\cdot67\cdot331\cdot1933^2$ | 17 | 4557526410415 |
| $N_2=746118080608592159775$ | $3^{17}\cdot5^2\cdot17\cdot131\cdot151\cdot829^2$ | 17 | 5777583543925 |
| $N_3=8777178125762635070955$ | $3^{19}\cdot5\cdot11\cdot61\cdot643\cdot1871^2$ | 19 | 7551810306865 |

Each listed number is primitive abundant in the strict sense above, and each is pseudoperfect. Their proper-divisor subset certificates are checked separately in `OddBoundary17.lean` and `OddBoundary19.lean`.

The statement has no absolute upper bound on $n$. In particular, $N_3$ lies above $10^{21}$, although the first two values lie below $10^{21}$.

## Why the search is finite

Let $S=\sigma(m)$. Multiplicativity and abundance give

$$\frac{3^{a+1}-1}{2}S>2\cdot3^a m,$$

which implies $4m<3S$. Since $n/3$ is a proper divisor and therefore deficient,

$$\frac{3^a-1}{2}S<2\cdot3^{a-1}m.$$

The resulting upper ratio is decreasing as $a$ increases. Therefore $a\ge17$ forces

$$129140162S<172186884m.$$

The necessary window is consequently

$$0<m<B,\qquad4m<3S,\qquad129140162S<172186884m.$$

The prime factors of $m$ are odd, begin at least at five, and occur in strictly increasing order. There are at least five such primes, and the largest has exponent at least two. This gives finite lower bounds for the product of any unfinished prime tail. At eleven remaining primes the minimum already exceeds the cap; the certificate therefore treats tail lengths five through ten.

The exact search finds precisely three cofactor products in the window:

| $m$ | $\sigma(m)$ |
|---:|---:|
| 4557526410415 | 6076701910656 |
| 5777583543925 | 7703444751552 |
| 7551810306865 | 10069080412608 |

The Lean checker proves absence outside this list, rather than trusting the Python program's claim that it has enumerated every solution. Its pruning rules are proved theorems about product lower bounds, lower and upper bounds for abundancy ratios, exponent splitting, prime splitting, and monotonic jumps over impossible prime intervals. The only new terminal rule relative to the A18 checker closes a branch with no remaining primes when its product belongs to the explicit exceptional set.

The Python generator uses exact integers. It emits 279,528 visited search states, 1,539 compositional certificate chunks and 193 certificate modules, totaling about 1.74 MB of generated certificate text. Its output remains untrusted: every boolean certificate check is reduced by Lean's kernel using `decide +kernel`. No `native_decide`, additional axiom, or external primality oracle is part of the proof.

## From three cofactors to three numbers

The elementary step that removes any bound on $a$ is an antichain property. Suppose $3^a m$ and $3^b m$ are both primitive abundant, with all proper divisors deficient. If $a<b$, the first is a proper abundant divisor of the second, which contradicts primitivity. The same applies with $a$ and $b$ reversed. Hence the two numbers must coincide.

Each of the three exceptional cofactors is already realized by a checked primitive abundant number, namely $N_1$, $N_2$ or $N_3$. Thus any primitive abundant number with that cofactor equals its checked representative. No search over arbitrarily large exponents is needed.

For comparison, the third cofactor at exponent 17 yields

$$3^{17}\cdot7551810306865=975242013973626118995.$$

This number is deficient, with

$$2n-\sigma(n)=4365335881638.$$

That exact deficiency is also proved in Lean. It explains why the classification restricted to $n<10^{21}$ has only $N_1$ and $N_2$, while the cofactor classification without an absolute size cutoff has three values.

## Consequences

### Exact classification below $10^{21}$

In the structural class above, imposing $n<10^{21}$ leaves exactly $N_1$ and $N_2$. They are both pseudoperfect. This refines the earlier H4/A18 absence result to a complete finite description at the valuation-17 boundary.

### Sharp cofactor bound for primitive abundant numbers

For the same structural class with $a\ge18$,

$$\boxed{m\ge7551810306865}.$$

Equality occurs exactly at $N_3$. Thus this constant is sharp for the stated class. Equivalently,

$$n\ge7551810306865\cdot3^a.$$

This minimizes the cofactor, not necessarily the absolute value of $n$ among all members with $a\ge18$. A member at valuation 18 with a larger cofactor could still lie below $N_3$.

If additionally $a\ne19$, all three exceptional values are excluded, and the stronger bound is

$$m\ge7743524375140.$$

Combining the valuation-18 case of this stronger bound with the sharp bound at valuation 19 or larger yields the uniform consequence

$$a\ge18\quad\Longrightarrow\quad n\ge3000000000000158243460>3\cdot10^{21}.$$

In particular, for $a\ge20$ this gives a lower bound for every primitive abundant number in the stated class:

$$n\ge7743524375140\cdot3^{20}=27000000000001424191140>27\cdot10^{21}.$$

There is a separate prime-count refinement. Each of the three exceptional numbers has exactly six distinct prime factors. Therefore a primitive abundant number in the stated class with **at least seven** distinct prime factors satisfies the full cap $m\ge7743524375140$ already for $a\ge17$, without a weirdness hypothesis.

### Cofactor bound for primitive abundant weird numbers

If $n$ is also weird, all three exceptional values are excluded because they are pseudoperfect. Already for $a\ge17$,

$$\boxed{n\ge7743524375140\cdot3^a}.$$

This conclusion retains every structural hypothesis, particularly the strict primitivity condition and the repeated largest prime. It is not a global exclusion of all odd weird numbers below $27\cdot10^{21}$.

### The usual definition of primitive weird numbers

The companion module `OddValuation17PrimitiveWeird.lean` states the same bounds using the usual divisor-minimal formulation: $n$ is weird and no proper divisor of $n$ is weird. For a weird number, this is equivalent to all proper divisors being deficient. Indeed, pseudoperfectness passes to every positive multiple by scaling a representing divisor subset. A perfect proper divisor would therefore make $n$ pseudoperfect. An abundant proper divisor that is not weird is also pseudoperfect, with the same contradiction.

Thus the cofactor and size bounds apply to odd primitive weird numbers with at least six distinct prime factors and a repeated largest prime, without a separately supplied primitive-abundant premise. The restriction to primitive weird numbers remains essential: passing from an arbitrary weird number to a primitive weird divisor need not preserve the valuation or repeated-largest-prime conditions.

## Relationship to prior work

The finite checker and its ratio bounds extend the user's H4 proof in Left to Solve PR [149992](https://github.com/lefttosolve2/open-math-agents/pull/149992), and reuse the independently completed A18 modules. The exact three-value structural classification and the cofactor bounds are the research outputs here; the examples are not claimed as numerical records.

Wenjie Fang, [“Searching on the boundary of abundance for odd weird numbers”](https://arxiv.org/abs/2207.12906), arXiv:2207.12906 (2022), proves computationally that no odd weird number exists below $10^{21}$. Theorem 1.2 also excludes odd weird numbers with $n<10^{28}$ and abundance $\sigma(n)-2n<10^{14}$. The latter result already covers the entire weird-exclusion region obtained here, as the following explicit comparison shows.

Let $\delta=3S-4m\ge1$. The deficiency of $n/3$ gives $3^{a-1}\delta<S$, while

$$E=\sigma(n)-2n=\frac{3^a\delta-S}{2}<S,\qquad n=3^a m<3Sm.$$

Our window and $m<B$ imply

$$S\le10324699246801<1.033\cdot10^{13}$$

and therefore

$$n<239848680850748452409041017<2.4\cdot10^{26}<10^{28},\qquad E<10^{14}.$$

This is a direct mathematical inference from our hypotheses and Fang's published region, not an additional unproved empirical comparison. **The weird-exclusion corollaries are consequently not new numerical exclusion records relative to Fang's Theorem 1.2.** Their contribution is an independent kernel-checked certificate and a precise structural formulation. The exact three-value classification of primitive abundant numbers, the sharp cofactor bound, and its unique equality case are distinct structural content not asserted by Fang's no-weird theorem. The examples themselves lie in a range already enumerated by prior work and are not claimed as discoveries of previously unknown numbers.

Jacob Liddy's 2018 honors thesis, [“An algorithm to determine all odd primitive abundant numbers with d prime divisors”](https://ideaexchange.uakron.edu/honors_research_projects/728/), states in its repository abstract that every odd weird number has at least six distinct prime divisors. Jeffrey Riedl is identified there as the research sponsor. The review accessed that abstract; it did not independently obtain the full thesis PDF.

The focused review found no previously stated valuation-18 sharp cofactor constant or three-value classification of this precise slice. This is evidence of a specific refinement, not a claim that no unpublished enumeration could already contain the three examples.

## Reproduction and trust boundary

The portable generator and sequential checker are `generate_certificate.py` and `check_modules.py` in this directory. In the packaged repository layout, pass `--project-directory` to the checker if the sibling `lean` directory is not automatically detected, and `--lean-bin` if the pinned executable directory is outside `PATH`.

From the packaged `research/weird470-refinements` root, after the existing dependencies have been built, the commands are:

```sh
python3 computation/odd_seventeen/generate_certificate.py
python3 computation/odd_seventeen/check_modules.py --memory 7000
```

The default cap is 7,000 MB. A separate regeneration into a different directory produced all 193 certificate modules byte for byte identically; this portability check is recorded in `relocation_test_results.json`.

The checker resolves `LEAN_PATH` with Lake once and invokes Lean directly for each module, avoiding a resident Lake wrapper during expensive kernel reduction. It preserves the proof dependency order. Resource logs record elapsed time, return status and peak child RSS. A failed 4,500 MB check of Certificate034 was repeated without changing its source; the direct 7,000 MB attempt passed in 185.07 seconds with peak RSS 6,096,128 KiB. These are resource limits rather than additional assumptions in the proof.

After the finite certificate, the runner checks the final modules and both audits sequentially. Their clean outputs are retained as `odd17_axioms.txt` and `odd17_primitive_weird_axioms.txt`. The exact-statement guards ensure that no classifier premise or unfinished hypothesis remains in the public results.
