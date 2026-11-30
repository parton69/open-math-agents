/-
Kernel-checkable Lucas certificates for a dyadic residue-family example.
Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro), 2026-11-30.
Factorizations and witnesses were found externally; all certificate equations and
all primality conclusions are proved in Lean using lucas_primality and
reduce_mod_char, with every certificate checked by the kernel.
Apache-2.0.
-/
import DyadicFamily
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

namespace WeirdAbundance.DyadicPrimes

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem prime_7202080819 : Nat.Prime 7202080819 := by
  apply lucas_primality 7202080819 2
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 7202080819 - 1 = 2 * 3 ^ 4 * 71 * 626159 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h
    · have heq : ell = 2 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 71 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 626159 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem first_prime_at_seventeen : Nat.Prime 2251816993030177 := by
  apply lucas_primality 2251816993030177 5
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 2251816993030177 - 1 = 2 ^ 5 * 3 ^ 7 * 11 * 13 ^ 2 * 331 * 52291 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 11 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 13 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 331 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 52291 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem second_prime_at_seventeen : Nat.Prime 295156912361430581351 := by
  apply lucas_primality 295156912361430581351 7
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 295156912361430581351 - 1 = 2 * 5 ^ 2 * 7 ^ 3 * 23 * 107 * 971 * 7202080819 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h | h
    · have heq : ell = 2 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 5 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 7 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 23 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 107 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 971 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 7202080819 := (Nat.prime_dvd_prime_iff_eq hell prime_7202080819).mp h
      subst ell
      reduce_mod_char
      decide

/-- A fully certified member of the dyadic family, with abundance very close
in relative terms to x^5. No claim of a new weird-number record is made. -/
theorem primitive_weird_at_seventeen :
    (2 ^ 50 * 2251816993030177 * 295156912361430581351).Weird ∧
      ∀ a ∈ (2 ^ 50 * 2251816993030177 * 295156912361430581351).properDivisors,
        ¬ a.Weird := by
  exact DyadicFamily.primitive_weird_of_primes 17 2251816993030177 295156912361430581351
    (by norm_num) first_prime_at_seventeen second_prime_at_seventeen
    (by norm_num [DyadicFamily.first, DyadicFamily.core, DyadicFamily.offset])
    (by norm_num [DyadicFamily.second, DyadicFamily.first,
      DyadicFamily.core, DyadicFamily.offset])

theorem excess_at_seventeen : DyadicFamily.excess 131072 = 38679427831177500409983536 := by
  norm_num [DyadicFamily.excess, DyadicFamily.second, DyadicFamily.first,
    DyadicFamily.core, DyadicFamily.offset]

end WeirdAbundance.DyadicPrimes
