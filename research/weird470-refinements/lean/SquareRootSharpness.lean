/-
Sharpness of the quadratic coefficient along genuine dyadic arithmetic cores.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
The witness family is block-free and has large excess. Its two factors are not
assumed prime, so this proves no asymptotic optimality for actual weird numbers.
-/
import UnitConstantSharpness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WeirdAbundance.SquareRootSharpness
open WeirdAbundance.DyadicFamily
set_option maxHeartbeats 2000000

private lemma core_lower (x : ℤ) (hx : 32 ≤ x) : 3 ≤ core x := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 32) hx 3
  dsimp [core]
  norm_num at h
  omega

/-- The explicit family's squared excess loses at most a linear relative error. -/
lemma quadratic_deficit_bound (x : ℤ) (hx : 32 ≤ x) :
    x ^ 10 - 52 * x ^ 9 < excess x ^ 2 := by
  have hx0 : 0 < x := by omega
  have hx26 : 0 < x - 26 := by omega
  have hL : 0 ≤ x ^ 5 - 26 * x ^ 4 := by
    have hprod : 0 < x ^ 4 * (x - 26) := by positivity
    nlinarith only [hprod]
  have hpow := pow_le_pow_left₀ hL (UnitSharpness.linear_deficit_bound x hx) 2
  have hrem : 0 < 676 * x ^ 8 := by positivity
  nlinarith only [hpow, hrem]

/-- Twice the dyadic-model integer has the matching leading monomial x^10. -/
lemma size_upper_bound (x : ℤ) (hx : 32 ≤ x) :
    (core x + 1) * first x * second x ≤ x ^ 10 + 6 * x ^ 9 := by
  have hx0 : 0 ≤ x := by omega
  have hx32 : 0 ≤ x - 32 := by omega
  have hx4 : 0 ≤ x - 4 := by omega
  have hparam := admissible x hx
  have hM := core_lower x hx
  have hp0 : 0 ≤ first x := by
    dsimp [first]
    linarith only [hM, hparam.1]
  have hq0 : 0 ≤ second x := hp0.trans hparam.2.2.1.le
  have hpb : first x ≤ x ^ 3 + x ^ 2 := by rw [first_formula]; omega
  have hqb : second x ≤ x ^ 4 + 4 * x ^ 3 := by
    have hpoly : 0 ≤ (x - 32) ^ 2 + 42 * (x - 32) + 217 := by positivity
    rw [second_formula]
    nlinarith only [hpoly]
  have hprod := mul_le_mul hpb hqb hq0 (show 0 ≤ x ^ 3 + x ^ 2 by positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ x ^ 3 by positivity)
  have hrem : 0 ≤ x ^ 8 * (x - 4) := by positivity
  calc
    (core x + 1) * first x * second x = x ^ 3 * (first x * second x) := by
      dsimp [core]
      ring
    _ ≤ x ^ 3 * ((x ^ 3 + x ^ 2) * (x ^ 4 + 4 * x ^ 3)) := hmul
    _ ≤ x ^ 10 + 6 * x ^ 9 := by nlinarith only [hrem]

/-- An explicit rational margin for the larger denominator (M+1)pq=2n. -/
lemma rational_margin (x b : ℤ) (hx : 32 ≤ x) (hb : 1 ≤ b) (hscale : 58 * b < x) :
    (b - 1) * ((core x + 1) * first x * second x) < b * excess x ^ 2 := by
  have hx0 : 0 < x := by omega
  have hupper := mul_le_mul_of_nonneg_left (size_upper_bound x hx)
    (show 0 ≤ b - 1 by omega)
  have hlower := mul_lt_mul_of_pos_left (quadratic_deficit_bound x hx)
    (show 0 < b by omega)
  have hgap : 0 < x - 58 * b + 6 := by omega
  have hprod : 0 < x ^ 9 * (x - 58 * b + 6) := by positivity
  have hmargin : (b - 1) * (x ^ 10 + 6 * x ^ 9) <
      b * (x ^ 10 - 52 * x ^ 9) := by nlinarith only [hprod]
  exact hupper.trans_lt (hmargin.trans hlower)

/-- Every rational a/b<1 is exceeded by both quadratic ratios at a dyadic point. -/
theorem family_exceeds_smaller_coefficient (a b : ℤ) (hb : 0 < b) (hab : a < b) :
    ∃ m : ℕ, 5 ≤ m ∧
      a * (core ((2 : ℤ) ^ m) * first ((2 : ℤ) ^ m) * second ((2 : ℤ) ^ m)) <
        b * excess ((2 : ℤ) ^ m) ^ 2 ∧
      a * ((core ((2 : ℤ) ^ m) + 1) * first ((2 : ℤ) ^ m) * second ((2 : ℤ) ^ m)) <
        b * excess ((2 : ℤ) ^ m) ^ 2 := by
  let m : ℕ := 58 * b.toNat + 5
  have hm : 5 ≤ m := by dsimp [m]; omega
  have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hmcast : (m : ℤ) = 58 * b + 5 := by
    dsimp [m]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hbcast]
  have hpow : (m : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast m.lt_two_pow_self
  let x : ℤ := 2 ^ m
  have hx : 32 ≤ x := by
    dsimp [x]
    calc
      (32 : ℤ) = 2 ^ (5 : ℕ) := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hscale : 58 * b < x := by dsimp [x]; linarith only [hpow, hmcast]
  have hmargin := rational_margin x b hx (by omega) hscale
  have hparam := admissible x hx
  have hM := core_lower x hx
  have hp0 : 0 ≤ first x := by dsimp [first]; linarith only [hM, hparam.1]
  have hq0 : 0 ≤ second x := hp0.trans hparam.2.2.1.le
  have hpq0 : 0 ≤ first x * second x := mul_nonneg hp0 hq0
  have hM0 : 0 ≤ core x := by omega
  have hD0 : 0 ≤ core x * first x * second x := by positivity
  have hN0 : 0 ≤ (core x + 1) * first x * second x := by positivity
  have hD : core x * first x * second x ≤ (core x + 1) * first x * second x := by
    nlinarith only [hpq0]
  have hDmul := mul_le_mul_of_nonneg_left hD (show 0 ≤ b - 1 by omega)
  have ha : a ≤ b - 1 := by omega
  have haD := mul_le_mul_of_nonneg_right ha hD0
  have haN := mul_le_mul_of_nonneg_right ha hN0
  exact ⟨m, hm, haD.trans_lt (hDmul.trans_lt hmargin), haN.trans_lt hmargin⟩

/-- No rational coefficient below one bounds E²/(Mpq) on the dyadic family. -/
theorem family_core_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ m : ℕ, 5 ≤ m →
      b * excess ((2 : ℤ) ^ m) ^ 2 ≤
        a * (core ((2 : ℤ) ^ m) * first ((2 : ℤ) ^ m) * second ((2 : ℤ) ^ m))) : b ≤ a := by
  by_contra hn
  obtain ⟨m, hm, hcore, _⟩ := family_exceeds_smaller_coefficient a b hb (lt_of_not_ge hn)
  exact (not_lt_of_ge (huniform m hm)) hcore

/-- The same lower coefficient applies with the larger denominator (M+1)pq=2n. -/
theorem family_size_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ m : ℕ, 5 ≤ m →
      b * excess ((2 : ℤ) ^ m) ^ 2 ≤
        a * ((core ((2 : ℤ) ^ m) + 1) * first ((2 : ℤ) ^ m) * second ((2 : ℤ) ^ m))) : b ≤ a := by
  by_contra hn
  obtain ⟨m, hm, _, hsize⟩ := family_exceeds_smaller_coefficient a b hb (lt_of_not_ge hn)
  exact (not_lt_of_ge (huniform m hm)) hsize

/-- Arithmetic optimality persists with a dyadic core and excess at least q.
There is no primality hypothesis and no actual-weird optimality assertion. -/
theorem dyadic_model_core_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      (∃ m : ℕ, 1 ≤ m ∧ M = (2 : ℤ) ^ (3 * m) - 1) →
      b * E ^ 2 ≤ a * (M * p * q)) : b ≤ a := by
  apply family_core_coefficient_lower_bound a b hb
  intro m hm
  let x : ℤ := 2 ^ m
  have hx : 32 ≤ x := by
    dsimp [x]
    calc
      (32 : ℤ) = 2 ^ (5 : ℕ) := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hM := core_lower x hx
  obtain ⟨hd, hdM, hqp, hEq, hfree⟩ := admissible x hx
  have hp0 : 0 < first x := by dsimp [first]; linarith only [hM, hd]
  have hE0 : 0 < excess x := (hp0.trans hqp).trans_le hEq
  exact huniform (core x) (offset x) (first x) (second x) (excess x)
    hM hd hdM rfl hqp rfl hE0 hfree hEq
    ⟨m, by omega, core_power_two m⟩

/-- Arithmetic optimality persists with a dyadic core and excess at least q.
There is no primality hypothesis and no actual-weird optimality assertion. -/
theorem dyadic_model_size_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      (∃ m : ℕ, 1 ≤ m ∧ M = (2 : ℤ) ^ (3 * m) - 1) →
      b * E ^ 2 ≤ a * ((M + 1) * p * q)) : b ≤ a := by
  apply family_size_coefficient_lower_bound a b hb
  intro m hm
  let x : ℤ := 2 ^ m
  have hx : 32 ≤ x := by
    dsimp [x]
    calc
      (32 : ℤ) = 2 ^ (5 : ℕ) := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hM := core_lower x hx
  obtain ⟨hd, hdM, hqp, hEq, hfree⟩ := admissible x hx
  have hp0 : 0 < first x := by dsimp [first]; linarith only [hM, hd]
  have hE0 : 0 < excess x := (hp0.trans hqp).trans_le hEq
  exact huniform (core x) (offset x) (first x) (second x) (excess x)
    hM hd hdM rfl hqp rfl hE0 hfree hEq
    ⟨m, by omega, core_power_two m⟩

end WeirdAbundance.SquareRootSharpness
