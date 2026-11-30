/-
Abundance bounds along a congruence class of the binary exponent.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
-/
import Stability

namespace WeirdAbundance.ExponentProgressions

set_option maxHeartbeats 200000

/-- At exponents 60t+2, the first six odd offsets from the power of two
have fixed small prime divisors. -/
theorem prime_offset_fifteen (t p : ℕ) (ht : 1 ≤ t) (hp : p.Prime)
    (hbelow : 2 ^ (60 * t + 2) ≤ p) : 2 ^ (60 * t + 2) + 13 ≤ p := by
  let T : ℕ := 2 ^ (60 * t + 2)
  have hTlarge : 13 < T := by
    have hh : (2 : ℕ) ^ 4 ≤ 2 ^ (60 * t + 2) := by
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [T]
    norm_num at hh ⊢
    omega
  have h2 : T % 2 = 0 := by
    dsimp [T]
    norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h3 : T % 3 = 1 := by
    dsimp [T]
    norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h5 : T % 5 = 4 := by
    dsimp [T]
    norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h7 : T % 7 = 4 := by
    dsimp [T]
    norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h11 : T % 11 = 4 := by
    dsimp [T]
    norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h13 : T % 13 = 4 := by
    dsimp [T]
    norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  change T ≤ p at hbelow
  change T + 13 ≤ p
  have hp13 : 13 < p := lt_of_lt_of_le hTlarge hbelow
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left
    (ne_of_gt (lt_trans (by decide : 2 < 13) hp13))
  by_contra hn
  have cases : p = T + 1 ∨ p = T + 3 ∨ p = T + 5 ∨
      p = T + 7 ∨ p = T + 9 ∨ p = T + 11 := by
    clear h3 h5 h7 h11 h13
    omega
  rcases cases with hh | hh | hh | hh | hh | hh
  · have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero (by norm_num [hh, Nat.add_mod, h5])
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · norm_num at he
    · exact (ne_of_lt (lt_of_le_of_lt (by decide) hp13)) he
  · have hd : 7 ∣ p := Nat.dvd_of_mod_eq_zero (by norm_num [hh, Nat.add_mod, h7])
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · norm_num at he
    · exact (ne_of_lt (lt_of_le_of_lt (by decide) hp13)) he
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by norm_num [hh, Nat.add_mod, h3])
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · norm_num at he
    · exact (ne_of_lt (lt_of_le_of_lt (by decide) hp13)) he
  · have hd : 11 ∣ p := Nat.dvd_of_mod_eq_zero (by norm_num [hh, Nat.add_mod, h11])
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · norm_num at he
    · exact (ne_of_lt (lt_of_le_of_lt (by decide) hp13)) he
  · have hd : 13 ∣ p := Nat.dvd_of_mod_eq_zero (by norm_num [hh, Nat.add_mod, h13])
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · norm_num at he
    · exact (ne_of_lt (lt_of_le_of_lt (by decide) hp13)) he
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by norm_num [hh, Nat.add_mod, h3])
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · norm_num at he
    · exact (ne_of_lt (lt_of_le_of_lt (by decide) hp13)) he

open Finset

/-- For every positive t, weird numbers with k=60t+1 obey a one-fifteenth
quadratic bound. This is a necessary condition, not an existence theorem. -/
theorem weird_abundance_fifteen (t p q : ℕ) (ht : 1 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ (60 * t + 1) * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ (60 * t + 2) - 1
    let E : ℤ := (∑ x ∈ (2 ^ (60 * t + 1) * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ (60 * t + 1) * p * q : ℕ) : ℤ)
    15 * E < M * (M + 15) := by
  have hp2 : p ≠ 2 := by
    intro hh
    obtain ⟨u, hu⟩ := hpodd
    omega
  have hlower := weird_small_prime_lower hp hq hp2 hw
  have hlower' : 2 ^ (60 * t + 2) ≤ p := by simpa [Nat.add_assoc] using hlower
  have hoff := prime_offset_fifteen t p ht hp hlower'
  have hoff' : (2 : ℤ) ^ (60 * t + 2) + 13 ≤ (p : ℤ) := by
    exact_mod_cast hoff
  have hscale : (64 : ℤ) * 15 ^ 3 < (2 : ℤ) ^ (60 * t + 2) - 1 := by
    have hh : (2 : ℤ) ^ 18 ≤ 2 ^ (60 * t + 2) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hh ⊢
    omega
  have hb := Stability.weird_tail_bound (60 * t + 1) p q (by omega)
    hp hq hpodd hqodd hpq hw 15 (by norm_num)
    (by simpa [Nat.add_assoc] using hscale)
    (by simpa [Nat.add_assoc] using (show (15 : ℤ) ≤
      (p : ℤ) - ((2 : ℤ) ^ (60 * t + 2) - 1) + 1 by omega))
  simpa [Nat.add_assoc] using hb

end WeirdAbundance.ExponentProgressions
