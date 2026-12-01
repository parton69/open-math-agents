/-
Explicit Lucas certificates for the variable dyadic example m=24,c=157.
No discovery or size-record claim. Generated Lean awaits kernel verification.
-/
import DyadicGeneral
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

namespace WeirdAbundance.VariableCPrimes

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem prime_1447 : Nat.Prime 1447 := by
  apply lucas_primality 1447 3
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 1447 - 1 = 2 * 3 * 241 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h
    · have heq : ell = 2 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 241 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_3061 : Nat.Prime 3061 := by
  apply lucas_primality 3061 6
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 3061 - 1 = 2 ^ 2 * 3 ^ 2 * 5 * 17 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 5 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 17 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_489761 : Nat.Prime 489761 := by
  apply lucas_primality 489761 3
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 489761 - 1 = 2 ^ 5 * 5 * 3061 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 5 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3061 := (Nat.prime_dvd_prime_iff_eq hell prime_3061).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_1523 : Nat.Prime 1523 := by
  apply lucas_primality 1523 2
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 1523 - 1 = 2 * 761 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h
    · have heq : ell = 2 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 761 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_2796229 : Nat.Prime 2796229 := by
  apply lucas_primality 2796229 6
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 2796229 - 1 = 2 ^ 2 * 3 ^ 3 * 17 * 1523 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 17 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 1523 := (Nat.prime_dvd_prime_iff_eq hell prime_1523).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_4722366764341975018609 : Nat.Prime 4722366764341975018609 := by
  apply lucas_primality 4722366764341975018609 17
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 4722366764341975018609 - 1 = 2 ^ 4 * 3 ^ 2 * 13 * 19 * 67 * 1447 * 489761 * 2796229 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 13 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 19 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 67 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 1447 := (Nat.prime_dvd_prime_iff_eq hell prime_1447).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 489761 := (Nat.prime_dvd_prime_iff_eq hell prime_489761).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 2796229 := (Nat.prime_dvd_prime_iff_eq hell prime_2796229).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_213989 : Nat.Prime 213989 := by
  apply lucas_primality 213989 2
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 213989 - 1 = 2 ^ 2 * 61 * 877 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 61 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 877 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_1621 : Nat.Prime 1621 := by
  apply lucas_primality 1621 2
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 1621 - 1 = 2 ^ 2 * 3 ^ 4 * 5 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 5 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_729451 : Nat.Prime 729451 := by
  apply lucas_primality 729451 3
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 729451 - 1 = 2 * 3 ^ 2 * 5 ^ 2 * 1621 by norm_num] at hdvd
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
    · have heq : ell = 5 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 1621 := (Nat.prime_dvd_prime_iff_eq hell prime_1621).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_18289 : Nat.Prime 18289 := by
  apply lucas_primality 18289 13
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 18289 - 1 = 2 ^ 4 * 3 ^ 2 * 127 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 127 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_28104925769 : Nat.Prime 28104925769 := by
  apply lucas_primality 28104925769 6
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 28104925769 - 1 = 2 ^ 3 * 47 * 61 * 67 * 18289 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 47 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 61 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 67 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 18289 := (Nat.prime_dvd_prime_iff_eq hell prime_18289).mp h
      subst ell
      reduce_mod_char
      decide

theorem prime_79228908648168414443901911531 : Nat.Prime 79228908648168414443901911531 := by
  apply lucas_primality 79228908648168414443901911531 2
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 79228908648168414443901911531 - 1 = 2 * 5 * 23 * 233 * 337 * 213989 * 729451 * 28104925769 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h | h | h
    · have heq : ell = 2 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 5 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 23 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 233 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 337 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 213989 := (Nat.prime_dvd_prime_iff_eq hell prime_213989).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 729451 := (Nat.prime_dvd_prime_iff_eq hell prime_729451).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 28104925769 := (Nat.prime_dvd_prime_iff_eq hell prime_28104925769).mp h
      subst ell
      reduce_mod_char
      decide

theorem primitive_weird_at_twenty_four :
    (2 ^ 71 * 4722366764341975018609 * 79228908648168414443901911531).Weird ∧
      ∀ a ∈ (2 ^ 71 * 4722366764341975018609 * 79228908648168414443901911531).properDivisors, ¬ a.Weird := by
  exact DyadicGeneral.primitive_weird_of_primes 24 4722366764341975018609 79228908648168414443901911531 157
    (by norm_num) (by norm_num) (by norm_num) prime_4722366764341975018609 prime_79228908648168414443901911531
    (by norm_num [DyadicGeneral.first, DyadicFamily.core, DyadicGeneral.offset])
    (by norm_num [DyadicGeneral.second, DyadicGeneral.first,
      DyadicFamily.core, DyadicGeneral.offset])

theorem excess_at_twenty_four :
    DyadicGeneral.excess 16777216 157 = 1022645456294093390771256056134800616 := by
  norm_num [DyadicGeneral.excess, DyadicGeneral.second, DyadicGeneral.first,
    DyadicFamily.core, DyadicGeneral.offset]

end WeirdAbundance.VariableCPrimes
