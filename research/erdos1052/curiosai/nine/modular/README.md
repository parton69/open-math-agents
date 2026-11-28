# Nine distinct odd primes

The main theorem is `OMA.ComponentSearch.no_nine_odd_prime_divisors` in `src/NineVerified.lean`. This source-only archive uses the official Left to Solve Lean environment and the merged Erdős 1052 reduction named in the mathematical notes. Sources were verified against the formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

Run the following in this extracted directory with the checkout from the event bootstrap. The checkout must already have the official reduction and Mathlib compiled.

```sh
sha256sum -c SHA256SUMS
python3 replay.py /absolute/path/to/formal-conjectures
```

The script compiles the 39 Lean source files one at a time and prints the audit of the main theorem. Generated object files and a log are written to a directory named build. A successful run exits zero. Use `--memory 12288` to set a per-process Lean memory ceiling in MiB.

The expected final axiom audit consists of `propext`, `Classical.choice`, and `Quot.sound`. All branch and primality witnesses are rechecked by Lean. The Cunningham data and Python discovery code are unnecessary for replay.
