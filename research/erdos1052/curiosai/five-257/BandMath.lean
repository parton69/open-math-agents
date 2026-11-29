import FastClass

/-! Rounding a forest abundance outward preserves both integer viability tests. -/
namespace OMA.UnitaryForest.Base10

set_option maxRecDepth 8192 in
theorem outward {d l : ℕ} (h : l*M≤coef d*10^24 ∧ coef d*10^24<(l+1)*M) :
    (l:ℚ)/10^24 ≤ U d ∧ U d < ((l:ℚ)+1)/10^24 := by
  have hm : 0<(M:ℚ) := by exact_mod_cast (by decide +kernel : 0<M)
  change (l:ℚ)/10^24 ≤ (coef d:ℚ)/M ∧ (coef d:ℚ)/M < ((l:ℚ)+1)/10^24
  constructor
  · apply (div_le_div_iff₀ (by norm_num) hm).mpr
    exact_mod_cast h.1
  · apply (div_lt_div_iff₀ hm (by norm_num)).mpr
    exact_mod_cast h.2

theorem test_rounded {x y : List ℕ} {d l : ℕ} (sx : ∀p∈x,0<p) (sy : ∀p∈y,0<p)
    (h : (l:ℚ)/10^24≤U d ∧ U d<((l:ℚ)+1)/10^24) (hx : score x≤U d) (hy : U d*score y<2) :
    numerator x*10^24≤x.prod*(l+1) ∧ l*numerator y<2*10^24*y.prod := by
  have hxp : 0<(x.prod:ℚ) := by exact_mod_cast List.prod_pos sx
  have hyp : 0<(y.prod:ℚ) := by exact_mod_cast List.prod_pos sy
  have hxf : score x=(numerator x:ℚ)/x.prod := (eq_div_iff hxp.ne').mpr (score_cross sx)
  have hyf : score y=(numerator y:ℚ)/y.prod := (eq_div_iff hyp.ne').mpr (score_cross sy)
  constructor
  · have hh := hx.trans_lt h.2
    rw [hxf] at hh
    have hz := (div_lt_div_iff₀ hxp (by norm_num : 0<(10:ℚ)^24)).mp hh
    rw [mul_comm ((l:ℚ)+1)] at hz
    exact_mod_cast hz.le
  · have hyp' : 0≤ score y := by rw [hyf];positivity
    have hh := (mul_le_mul_of_nonneg_right h.1 hyp').trans_lt hy
    rw [hyf,div_mul_div_comm] at hh
    have hz := (div_lt_iff₀ (mul_pos (by norm_num : 0<(10:ℚ)^24) hyp)).mp hh
    rw [←mul_assoc] at hz
    exact_mod_cast hz

end OMA.UnitaryForest.Base10
