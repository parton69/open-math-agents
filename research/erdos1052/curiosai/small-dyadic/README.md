# Unitary perfect integers with binary exponent at most thirteen

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. November 29, 2026.

If n is unitary perfect and the exponent of 2 in n is at most 13, then n equals 6, 60, 90, or 87360. The individual exponents of 2 in these four integers are 1, 2, 1, and 6. The new cases in this proof exclude exponents 12 and 13, without a prior bound on the number of odd prime divisors. The fifth known unitary perfect integer has binary exponent 18.

A fixed binary exponent bounds the number of odd prime-power components because each odd component contributes an even successor to the unitary divisor product. For exponent 12 the search partitions by the number of odd components. At each branch the reduced rational product of the remaining components bounds their least value, and the reduced denominator supplies compulsory prime bases. Fourteen finite cases cover all possible sizes. For exponent 13 the fixed-exponent enumerator closes the remaining possibilities directly. Both finite computations use ordinary kernel reduction. The source includes the soundness proofs and retains the original `Erdos1052.IsUnitaryPerfect` predicate. [Lean source](Through13.lean) · [Independent explicit statement and axiom audit](Through13Audit.lean)

The earlier exclusion through exponent 11 uses work by @Denyven, @mijuny, @ChristFollower873461, @Salofe, and Mikko Nyman, as credited in the Lean header. The prior literature through exponent 10 includes Subbarao, Cook, Newberry and Weber, *On Unitary Perfect Numbers* (1972). [Earlier fixed-exponent proof](https://github.com/lefttosolve2/open-math-agents/pull/71501) · [Related preceding search](https://github.com/lefttosolve2/open-math-agents/pull/69885)

From the pinned Left to Solve formal-conjectures checkout, with Mathlib cached, set `d` to the absolute path of this directory and run

```sh
lean_bin=$(lake env which lean)
mathlib_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$d:$mathlib_path" "$lean_bin" -j 1 -R "$d" -o "$d/Through13.olean" "$d/Through13.lean"
LEAN_PATH="$d:$mathlib_path" "$lean_bin" -j 1 -R "$d" "$d/Through13Audit.lean"
```

The theorem and the two new exponent lemmas depend on `propext`, `Classical.choice`, and `Quot.sound`. Source SHA-256 is `5842659a64dff1f94e484dfeb2f0bdae80eb93da860afc460108c59cb0cca613`.
