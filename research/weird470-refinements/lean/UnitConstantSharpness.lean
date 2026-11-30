/-
Integral sharpness certificates for the unit cubic constant on dyadic cores.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
The witnesses are arithmetic block-free tuples; primality is not asserted.
-/
import DyadicFamily

namespace WeirdAbundance.UnitSharpness

open WeirdAbundance.DyadicFamily

set_option maxHeartbeats 2000000

/-- The explicit dyadic family's deficit from x^5 is at most 26*x^4. -/
lemma linear_deficit_bound (x : ℤ) (hx : 32 ≤ x) :
    x ^ 5 - 26 * x ^ 4 ≤ excess x := by
  have hu : 0 ≤ x - 32 := by omega
  have hpoly : 0 ≤ 5 * (x - 32) ^ 4 + 511 * (x - 32) ^ 3 +
      18354 * (x - 32) ^ 2 + 259892 * (x - 32) + 1020080 := by positivity
  have he := excess_formula x
  nlinarith only [hpoly, he]

/-- A uniform cubic error estimate avoids limits and nonintegral powers. -/
lemma cubic_deficit_bound (x : ℤ) (hx : 32 ≤ x) :
    x ^ 15 - 78 * x ^ 14 < excess x ^ 3 := by
  have hx0 : 0 < x := by omega
  have hx26 : 0 < x - 26 := by omega
  have hL : 0 ≤ x ^ 5 - 26 * x ^ 4 := by
    have hprod : 0 < x ^ 4 * (x - 26) := by positivity
    nlinarith only [hprod]
  have hpow := pow_le_pow_left₀ hL (linear_deficit_bound x hx) 3
  have h3x : 0 < 3 * x - 26 := by omega
  have hrem : 0 < 676 * x ^ 12 * (3 * x - 26) := by positivity
  have hid : (x ^ 5 - 26 * x ^ 4) ^ 3 =
      x ^ 15 - 78 * x ^ 14 + 676 * x ^ 12 * (3 * x - 26) := by ring
  have hstrict : x ^ 15 - 78 * x ^ 14 < (x ^ 5 - 26 * x ^ 4) ^ 3 := by
    rw [hid]
    linarith only [hrem]
  exact hstrict.trans_le hpow

/-- For x>78b the family's cubic ratio exceeds (b-1)/b. -/
lemma rational_margin (x b : ℤ) (hx : 32 ≤ x) (hb : 1 ≤ b) (hscale : 78 * b < x) :
    (b - 1) * core x ^ 5 < b * excess x ^ 3 := by
  have hx0 : 0 < x := by omega
  have hcore0 : 0 ≤ core x := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 32) hx 3
    dsimp [core]
    norm_num at hpow
    omega
  have hcore : core x ≤ x ^ 3 := by dsimp [core]; omega
  have hpow := pow_le_pow_left₀ hcore0 hcore 5
  have hMbound : core x ^ 5 ≤ x ^ 15 := by simpa only [← pow_mul] using hpow
  have hMmul := mul_le_mul_of_nonneg_left hMbound (show 0 ≤ b - 1 by linarith only [hb])
  have hEbound := mul_lt_mul_of_pos_left (cubic_deficit_bound x hx) (show 0 < b by linarith only [hb])
  have hgap : 0 < x - 78 * b := sub_pos.mpr hscale
  have hprod : 0 < x ^ 14 * (x - 78 * b) := by positivity
  have hmargin : (b - 1) * x ^ 15 < b * (x ^ 15 - 78 * x ^ 14) := by
    calc
      (b - 1) * x ^ 15 < (b - 1) * x ^ 15 + x ^ 14 * (x - 78 * b) := by
        linarith only [hprod]
      _ = b * (x ^ 15 - 78 * x ^ 14) := by ring
  exact hMmul.trans_lt (hmargin.trans hEbound)

/-- Every rational coefficient a/b below one is exceeded at an explicit dyadic
member of the arithmetic family. This also handles negative a. -/
theorem family_exceeds_smaller_coefficient (a b : ℤ) (hb : 0 < b) (hab : a < b) :
    ∃ m : ℕ, 5 ≤ m ∧
      a * core ((2 : ℤ) ^ m) ^ 5 < b * excess ((2 : ℤ) ^ m) ^ 3 := by
  have hb1 : 1 ≤ b := by omega
  have ha : a ≤ b - 1 := by omega
  let m : ℕ := 78 * b.toNat + 5
  have hm : 5 ≤ m := by dsimp [m]; omega
  have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hmcast : (m : ℤ) = 78 * b + 5 := by
    dsimp [m]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hbcast]
  have hpow : (m : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast m.lt_two_pow_self
  have hx : (32 : ℤ) ≤ 2 ^ m := by
    calc
      (32 : ℤ) = 2 ^ (5 : ℕ) := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hscale : 78 * b < (2 : ℤ) ^ m := by linarith only [hpow, hmcast]
  have hmargin := rational_margin ((2 : ℤ) ^ m) b hx hb1 hscale
  have hM0 : 0 ≤ core ((2 : ℤ) ^ m) := by
    have hc := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 32) hx 3
    dsimp [core]
    norm_num at hc
    linarith only [hc]
  have hmul := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ core ((2 : ℤ) ^ m) ^ 5 by positivity)
  exact ⟨m, hm, hmul.trans_lt hmargin⟩

/-- Any uniform rational cubic coefficient on this dyadic family is at least one. -/
theorem family_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ m : ℕ, 5 ≤ m →
      b * excess ((2 : ℤ) ^ m) ^ 3 ≤ a * core ((2 : ℤ) ^ m) ^ 5) : b ≤ a := by
  by_contra hn
  obtain ⟨m, hm, hstrict⟩ := family_exceeds_smaller_coefficient a b hb (lt_of_not_ge hn)
  exact (not_lt_of_ge (huniform m hm)) hstrict

/-- No rational coefficient below one can hold for all block-free arithmetic
tuples with a genuine core 2^(3m)-1. Primality of p and q is not assumed. -/
theorem dyadic_model_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      (∃ m : ℕ, 1 ≤ m ∧ M = (2 : ℤ) ^ (3 * m) - 1) →
      b * E ^ 3 ≤ a * M ^ 5) : b ≤ a := by
  apply family_coefficient_lower_bound a b hb
  intro m hm
  let x : ℤ := 2 ^ m
  have hx : 32 ≤ x := by
    dsimp [x]
    calc
      (32 : ℤ) = 2 ^ (5 : ℕ) := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hM : 3 ≤ core x := by
    have hc := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 32) hx 3
    dsimp [core]
    norm_num at hc
    omega
  obtain ⟨hd, hdM, hqp, hEq, hfree⟩ := admissible x hx
  have hp0 : 0 < first x := by dsimp [first]; linarith only [hM, hd]
  have hE0 : 0 < excess x := (hp0.trans hqp).trans_le hEq
  exact huniform (core x) (offset x) (first x) (second x) (excess x)
    hM hd hdM rfl hqp rfl hE0 hfree hEq
    ⟨m, by omega, core_power_two m⟩

end WeirdAbundance.UnitSharpness
