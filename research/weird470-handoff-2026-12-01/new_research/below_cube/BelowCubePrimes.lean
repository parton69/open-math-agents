/-
Complementary-family example m=15,c=8. No record or priority claim.
-/
import BelowCube
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

namespace WeirdAbundance.BelowCubePrimes

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem prime_35185446092353 : Nat.Prime 35185446092353 := by
  apply lucas_primality 35185446092353 10
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 35185446092353 - 1 = 2 ^ 6 * 3 * 19 * 37 * 73 * 109 * 181 ^ 2 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 19 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 37 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 73 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 109 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 181 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide

theorem prime_17592723046177 : Nat.Prime 17592723046177 := by
  apply lucas_primality 17592723046177 5
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 17592723046177 - 1 = 2 ^ 5 * 3 * 19 * 37 * 73 * 109 * 181 ^ 2 by norm_num] at hdvd
    simp only [hell.dvd_mul, or_assoc] at hdvd
    rcases hdvd with h | h | h | h | h | h | h
    · have heq : ell = 2 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 3 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 19 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 37 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 73 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 109 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 181 := Nat.prime_eq_prime_of_dvd_pow hell (by norm_num) h
      subst ell
      reduce_mod_char
      decide

theorem prime_1152675213985517041 : Nat.Prime 1152675213985517041 := by
  apply lucas_primality 1152675213985517041 11
  · reduce_mod_char
  · intro ell hell hdvd
    rw [show 1152675213985517041 - 1 = 2 ^ 4 * 3 ^ 2 * 5 * 7 * 13 * 17592723046177 by norm_num] at hdvd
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
    · have heq : ell = 5 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 7 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 13 := (Nat.prime_dvd_prime_iff_eq hell (by norm_num)).mp h
      subst ell
      reduce_mod_char
      decide
    · have heq : ell = 17592723046177 := (Nat.prime_dvd_prime_iff_eq hell prime_17592723046177).mp h
      subst ell
      reduce_mod_char
      decide

theorem primitive_weird_at_fifteen :
    (2^44 * 35185446092353 * 1152675213985517041).Weird ∧
      ∀ a ∈ (2^44 * 35185446092353 * 1152675213985517041).properDivisors, ¬ a.Weird := by
  exact BelowCube.primitive_weird_of_primes 15 35185446092353 1152675213985517041 8
    (by norm_num) (by norm_num) (by norm_num) prime_35185446092353 prime_1152675213985517041
    (by norm_num [BelowCube.first,DyadicFamily.core,BelowCube.offset])
    (by norm_num [BelowCube.second,BelowCube.first,DyadicFamily.core,BelowCube.offset])

end WeirdAbundance.BelowCubePrimes
