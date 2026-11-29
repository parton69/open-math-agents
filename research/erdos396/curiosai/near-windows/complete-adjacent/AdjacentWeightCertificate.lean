import Mathlib

namespace OMA.AdjacentWeightCertificate

/-- The smooth lower row has no uncounted failures. The upper row count is
unrestricted. This weighted inequality holds before taking any asymptotic mean. -/
theorem pointwise_union {a b : ℕ} (s : Bool) (w : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ 66) :
    w * ((if s then (1 : ℝ) else 0) - (a : ℝ) - (b : ℝ)) ≤
      if s && decide (a = 0 ∧ b = 0) then 66 else 0 := by
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    have ha : 0 ≤ (a : ℝ) := by positivity
    have hb : 0 ≤ (b : ℝ) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  | true =>
    simp only [↓reduceIte, Bool.true_and, decide_eq_true_eq]
    by_cases h : a = 0 ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩
      simpa using hw'
    · simp only [if_neg h]
      have hs : 1 ≤ a + b := by omega
      have hs' : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hs
      exact mul_nonpos_of_nonneg_of_nonpos hw (by linarith)

/-- The tagged pair and any additional small bad prime fit strictly below half. -/
theorem budget :
    2 * (83 / 1000 : ℚ) + 1 / 3 < 1 / 2 ∧
    2 * (2 * (83 / 1000 : ℚ)) + 1 / 13 < 1 := by norm_num

/-- Outward-rounded rational inputs from the Dickman and harmonic recursions. -/
theorem positive_density_arithmetic :
    (1 : ℚ) / 2 ^ 78 <
      (27 / 10 ^ 17) * (1 / 2 * (3 / 83) ^ 2) / 66 *
        (12559 / 100000 - 11979 / 100000 - 1 / 1024 - 14 / 4096) := by
  norm_num

end OMA.AdjacentWeightCertificate

#print axioms OMA.AdjacentWeightCertificate.pointwise_union
#print axioms OMA.AdjacentWeightCertificate.budget
#print axioms OMA.AdjacentWeightCertificate.positive_density_arithmetic
