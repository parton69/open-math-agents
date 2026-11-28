# Restrictions on the exponent of 257

Suppose that 257 is the unique odd prime whose square divides a unitary perfect number n. Write its exponent as 2^t times an odd number. The theorem `OMA.Fermat257.excluded_dyadic_exponents` excludes t in {11,12,13,14,15,16,17,18,20,21,24,28,36,42,43,45}. These exclusions apply to all values of the exponent of 2 in n. The case t=10 remains open in this calculation.

For each t, the proof exhibits a prime q dividing 257^(2^t)+1 and verifies that congruence by repeated squaring. As the odd part of the exponent preserves this divisor, q is a simple component of n. Odd prime divisors of its successor propagate to other components. Two different simple successors sharing an odd prime other than 257 contradict unitary perfection, as does a successor divisible by its square. The chains and their prime certificates are given explicitly in Lean.

Use the event FormalConjectures checkout at 9097e2f90e66 with the event reduction `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1` built. Set `src` to an absolute copy of this directory and run from the FormalConjectures checkout.

```sh
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; for m in Pratt Orbit FermatPrimes FermatExclusions; do lean -j 1 -R "$1" -o "$1/$m.olean" "$1/$m.lean" || exit 1; done' _ "$src"
```

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. We credit @ayutaz for the prior exclusion work bounding the 2-adic valuation of the exponent below by 10 (Left to Solve note #200051), and the authors of the registered prime balance identity. The new certificates concern the sixteen explicitly displayed valuations.
