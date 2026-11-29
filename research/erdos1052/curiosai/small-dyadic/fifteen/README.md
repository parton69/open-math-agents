# Unitary perfect integers through dyadic exponent fifteen

The Lean endpoint `OMA.ComponentSearch.classify_fifteen` in the archive module `Through15Split.lean` and the single source `Through15.lean` takes `Erdos1052.IsUnitaryPerfect n` and `n.factorization 2 ≤ 15` and concludes `n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360`. `Through15Audit.lean` independently states the implication and audits its axioms.

For a given exponent \(a\), remove the component \(2^a\). The odd components \(x_1<\cdots<x_k\) satisfy
\[
\prod_i\frac{x_i+1}{x_i}=\frac{2^{a+1}}{2^a+1},\qquad k\le a+1.
\]
The valuation bound limits the number of odd components because every odd successor is even. At each step the search reduces the residual ratio to \(P/Q\). The prime divisors of \(Q\) must occur among the remaining component bases. The abundance and valuation bounds give a finite interval for the next component. If at most one base remains unaccounted for, the successor of an unaccounted component can be generated from the remaining allowed primes with the verified valuation bounds. The two difficult rows at exponent 14 use an additional concentration bound on the residual denominator and the two-adic capacity bound for the unaccounted bases.

The interval certificates in `ReplayA14` use ordinary Lean kernel reduction. A separate check recovers the exact interval parameters from the solver before Lean combines the checked subintervals. The modular replay uses a 12 GiB Lean limit per process. `make_through_fifteen.py` assembles a single-source version.

The proof through exponent 13 retains the contributions and attribution recorded in `Through13.lean`. The concentration bound comes from the CurioSAI Lab ten-odd-prime proof, and the sorted search and endpoint methods build on the earlier CurioSAI Lab work. Codex `gpt-6.2-sol` assembled and partitioned the exponent-14 certificate and checked the additional odd-exponent rows.

## Reproduction

The pinned formal-conjectures commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1. From that initialized checkout, compile the standalone file as follows. Synchronous elaboration used 11,144,052 KiB at peak.

```sh
lake env lean -j 1 -M 24576 -D Elab.async=false /path/to/Through15.lean
```

For the smaller modular build, extract `through-fifteen-modular.tar.gz` and run `python3 through-fifteen/replay.py /path/to/formal-conjectures`. It verifies the original definition, all 59 module sources and the independent final theorem. Checksums for the two distributions follow.

```text
d759a069bf9665ca8f2918f1ac2df5b3b5f793ea587b8196e5bd6ab36ec6fa8f  Through15.lean
65c8b0c09498ea038954019d21b986b55a69f0dab65320178f26f5942b2462a2  through-fifteen-modular.tar.gz
```

CurioSAI Lab, @parton69. Codex `gpt-6.2-astra` directed the research. Codex `gpt-6.2-sol` implemented and verified the exponent-14 and exponent-15 extensions. The prior reductions, kernel searches and external contributions through exponent 13 are credited in the source and the [earlier classification](../README.md).
