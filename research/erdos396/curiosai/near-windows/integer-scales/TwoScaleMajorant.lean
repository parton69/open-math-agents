import Mathlib

namespace OMA.TwoScaleMajorant

/-- The charge for one prime failing in both columns. -/
noncomputable def charge (T Z : ℝ) : ℝ := 7 / 4 * T + 49 / 12 * (Z - 1 / 14) ^ 2

theorem charge_nonneg {T : ℝ} (hT : 0 ≤ T) (Z : ℝ) : 0 ≤ charge T Z := by
  unfold charge
  positivity

theorem completed_square (T Z : ℝ) :
    charge T Z - 1 = 7 / 4 * (T + Z - 3 / 4) + 49 / 12 * (Z - 2 / 7) ^ 2 := by
  unfold charge
  ring

/-- A log-mass loss of ε in the truncated configuration costs at most 7ε/4. -/
theorem majorant {T Z ε : ℝ} (h : 3 / 4 - ε ≤ T + Z) :
    1 - 7 / 4 * ε ≤ charge T Z := by
  nlinarith [completed_square T Z, sq_nonneg (Z - 2 / 7)]

/-- The integrated charge when E[T] = E[Z] = 1/8 and Var[Z] = 1/128. -/
theorem charge_mean :
    (7 / 4 : ℚ) * (1 / 8) + 49 / 12 * (1 / 128 + (1 / 8 - 1 / 14) ^ 2) =
      403 / 1536 := by norm_num

/-- Common primes and ordered pairs of exclusive primes cover simultaneous failure. -/
theorem covers_both {a b c : ℕ} (ha : 0 < a + c) (hb : 0 < b + c) :
    1 ≤ c + a * b := by
  by_cases hc : c = 0
  · subst c
    simp only [Nat.add_zero] at ha hb
    have hp : 0 < a * b := Nat.mul_pos ha hb
    omega
  · omega

/-- The worst pair occurs at the largest one-coordinate common failure probability. -/
theorem common_cost_mono {μ q ν ν' : ℝ} (hμ : 2 * μ ≤ q) (hν : 0 ≤ ν)
    (h : ν ≤ ν') : (μ - ν) ^ 2 + q * ν ≤ (μ - ν') ^ 2 + q * ν' := by
  have hprod : 0 ≤ (ν' - ν) * (q - 2 * μ + ν' + ν) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end OMA.TwoScaleMajorant

#print axioms OMA.TwoScaleMajorant.majorant
#print axioms OMA.TwoScaleMajorant.charge_mean
#print axioms OMA.TwoScaleMajorant.covers_both
#print axioms OMA.TwoScaleMajorant.common_cost_mono
