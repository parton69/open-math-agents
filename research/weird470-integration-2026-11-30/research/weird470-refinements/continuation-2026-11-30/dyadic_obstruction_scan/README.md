# Exact finite search for dyadic near-cube obstructions

Run date: 2026-12-01.

## Result and scope

The exact integer computation found **no** `NearCubeCore(2^m−1)` obstruction
for any integer `1≤m≤10000`.

This is finite computational evidence. It is not a Lean certificate, a proof
for unbounded exponents, a proof that every exponent satisfies the unit cubic
abundance bound, or a solution of Erdős problem 470. No factorization,
floating-point number theory, GMP dependency, or Lean process was used.
All previously frozen proof sources and audits remain unchanged.

## Why there is only one possible divisor to test

The obstruction requires an integer `t` with

\[
2\le t<M,\qquad t\mid M,\qquad
t^3+t^2+t\le M,\qquad M^2<[t(t+1)]^3.
\]

The lower inequality implies `t³≤M`. Since `t≥2`,
`[t(t+1)]³<(t+1)^6`; the upper inequality and `M>0` therefore imply
`M<(t+1)³`. Consequently any witness is necessarily

\[
t=\lfloor\sqrt[3]{M}\rfloor.
\]

The scan computes this integer root using Newton iteration. For every
individual exponent it then verifies the exact certificate
`t³≤M<(t+1)³`, before checking divisibility and both obstruction inequalities.
Thus a floating-point rounding error cannot cause a missed candidate.

For `m>3`, the previous root in the same residue class modulo 3 gives the
upper starting value `2*t_(m−3)+2`, since `M_m=8M_(m−3)+7`. Each root took
exactly two Newton iterations in this run. The root-bracket check is performed
regardless of that observed iteration count.

## Counts

| Check | Number of exponents |
| --- | ---: |
| Scanned, with a verified integer cube-root bracket | 10000 |
| Root `t≥2` | 9997 |
| Root divides `M` | 3336 |
| Both near-cube inequalities hold, with `2≤t<M` | 1143 |
| Both inequalities hold and the root is odd | 588 |
| Full obstruction | **0** |

All 3333 exponents divisible by 3 have a cube-root divisor, but fail the upper
near-cube inequality. Explicitly, with `m=3j` and `t=2^j−1`, one has
`M=(t+1)³−1`; these familiar divisor hits are not obstructions. The two
additional small hits `m=1,2` have `t=1` and are outside the obstruction guard.

Apart from those cases, there was exactly one cube-root divisor hit in the
tested range:

\[
m=28,\quad M=268435455,\quad t=645,\quad M/t=416179.
\]

It fails the lower inequality by

\[
M-(t^3+t^2+t)=-317340.
\]

The upper inequality holds, with positive difference
`[t(t+1)]³−M²=282105586905975`. This example illustrates why divisibility alone
must not be treated as an obstruction.

The counts split by exponent residue are:

| `m mod 3` | Exponents | Cube-root divisor hits | Near-cube window hits | Odd window hits | Obstructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 3333 | 3333 | 0 | 0 | 0 |
| 1 | 3334 | 2 | 553 | 282 | 0 |
| 2 | 3333 | 1 | 590 | 306 | 0 |

## Reproducibility and resources

From `/workspace/scratch/4163180ef221`:

```bash
python3 integration470/new_research/dyadic_obstruction_scan/scan.py \
  --max-exponent 10000 --cpu-budget 40 --memory-mib 200 \
  --output-prefix integration470/new_research/dyadic_obstruction_scan/scan_10000
```

The code enforces a 200 MiB address-space cap and stops at the requested CPU
budget before starting another exponent. A separate operating-system CPU
limit allows only five further seconds as a final guard.

Observed resources were 0.689601 CPU seconds, 0.691314 wall seconds and a peak
resident set of 11136 KB, well below both limits. Python was 3.12.14.

Files:

- `scan.py`: complete reproducible implementation.
- `scan_10000.csv`: one deterministic row per exponent, recording all test flags.
- `scan_10000.json`: detailed counts, the exceptional divisor hit, metadata and
  SHA256 values.
- `manifest.json`: hashes of the delivered files and the formalization scope.

The deterministic digest of the complete sequence of checked integer roots is

```text
cf7a64f5e3d89f4681bcc0968dc2b752e8b316ea8804538f92670b889bb228ed
```

Its unambiguous binary serialization is specified in the JSON file.

## Would a finite Lean certificate be useful?

A certificate for a moderate range would be useful as an independently checked
regression test and as concrete evidence for the stronger conjecture that no
dyadic core is obstructed. Through `unit_of_no_near_cube`, a verified range
`1≤m≤B` would give the high-excess unit bound for every `0≤k<B`, with the
usual `k=0` vacuous guard. This is stronger on that finite interval than a
seven-ninths counting guarantee.

It would not strengthen the asymptotic seven-ninths theorem or the subsequent
density-one argument. A moderate finite certificate alone does not justify a
new reduction-tree branch or a substantial mathematical-priority claim.

The economical approach would be a reusable lemma reducing the obstruction
to the unique certified integer cube root, followed by small batches of
explicit integer certificates. The already proved `3∣m` exclusion can remove
one residue class symbolically. Root parity and the two window inequalities
discard most remaining candidates; only 588 candidates in this entire scan
need a nondivisibility check after those filters. A full-range Lean proof would
still need to certify the filters and root brackets, so those 588 rows alone
are not a complete certificate.

For a small first certificate, the range `m≤100` has only three odd candidates
inside the window: `m=14,32,58`. The corresponding counts are 25 for `m≤300`
and 57 for `m≤1000`. These figures come from the saved complete CSV and are
planning information, not separately formalized exclusions.

I recommend retaining this computation as research evidence, and considering
a compact moderate-range certificate only after the current platform checks
finish. No Lean certificate was generated or claimed during the memory hold.

## Prior-art check

The underlying rounded roots are not a new sequence:
[OEIS A017981](https://oeis.org/A017981) is `ceil(2^(m/3))`, which equals
`1+floor(cuberoot(2^m−1))` for integral `m≥0`; its page includes an exact
integer-root implementation. The present scan adds divisibility and the
specific near-cube inequalities to that familiar sequence.

Focused searches for the exact Mersenne cube-root divisibility condition and
the exceptional index pattern did not identify a matching range certificate.
That limited search does not establish a record or priority. The result is
reported only as an exact computation completed in this project.
