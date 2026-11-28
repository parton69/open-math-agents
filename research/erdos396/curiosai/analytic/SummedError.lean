import QuadraticInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OMA.QuadraticInterval
open Finset Real Filter Topology

noncomputable def intervalError (p : ℕ) : ℝ := 2*(2+log p)*sqrt (6*p*(2+log p))

private theorem error_nonneg (p : ℕ) : 0 ≤ intervalError p := by
  have := Real.log_natCast_nonneg p
  unfold intervalError
  positivity

/-- Summing the local Fourier discrepancy over arbitrary positive moduli below
`T^α`, for `α<2/3`, costs `o(T)`. Thus residue-class restrictions and primality
restrictions can be imposed at no cost to this error estimate. -/
theorem sum_interval_error_vanishes {α : ℝ} (hα : α<2/3)
    (S : ℝ → Finset ℕ)
    (hs : ∀ T, 1≤T → ∀ p ∈ S T, 0<p ∧ (p:ℝ)≤T^α) :
    Tendsto (fun T : ℝ => (∑ p ∈ S T, intervalError p)/T) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by linarith : 0<1-3*α/2)).tendsto_div_nhds_zero
  have hmain : Tendsto (fun T : ℝ => 54*(log T)^2/T^(1-3*α/2)) atTop (𝓝 0) := by
    have h := ht.const_mul 54
    simpa [Real.rpow_two,mul_div_assoc] using h
  apply squeeze_zero' ?_ ?_ hmain
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hn := Finset.sum_nonneg (s:=S T) (fun p _ => error_nonneg p)
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hlogT
    have hTpos : 0<T := by linarith
    have hTa : 0<T^α := Real.rpow_pos_of_pos hTpos _
    have hhalf : sqrt (T^α)=T^(α/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hTpos.le]; congr 1;ring
    have hcap : T^α≤T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (by linarith : α≤1)
    have per (p : ℕ) (hp : p∈ S T) : intervalError p ≤ 54*T^(α/2)*(log T)^2 := by
      obtain ⟨hp0,hpB⟩ := hs T hT p hp
      have hppos : (0:ℝ)<p := by exact_mod_cast hp0
      have hl : log p ≤ log T := Real.log_le_log hppos (hpB.trans hcap)
      have hLP := Real.log_natCast_nonneg p
      have hslog : sqrt (2+log p) ≤ 2+log p := by
        apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith [sq_nonneg (log p)]
      have hs6 : sqrt 6 ≤ (3:ℝ) := by norm_num [Real.sqrt_le_iff]
      have hsp : sqrt p≤T^(α/2) := hhalf ▸ Real.sqrt_le_sqrt hpB
      unfold intervalError
      rw [Real.sqrt_mul (by positivity : (0:ℝ)≤6*p),Real.sqrt_mul (by norm_num : (0:ℝ)≤6)]
      calc 2*(2+log p)*(sqrt 6*sqrt p*sqrt (2+log p))
          ≤ 2*(3*log T)*(3*T^(α/2)*(3*log T)) := by gcongr <;> linarith
        _ = _ := by ring
    have hsub : S T ⊆ Icc 1 ⌊T^α⌋₊ := by
      intro p hp
      obtain ⟨hp0,hpB⟩ := hs T hT p hp
      exact mem_Icc.mpr ⟨hp0,Nat.le_floor hpB⟩
    have hcard : (#(S T):ℝ) ≤ T^α := by
      have hc := card_le_card hsub
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
      exact (show (#(S T):ℝ) ≤ ⌊T^α⌋₊ by exact_mod_cast hc).trans (Nat.floor_le hTa.le)
    have hsum := sum_le_sum per
    rw [sum_const,nsmul_eq_mul] at hsum
    apply (div_le_div_iff₀ hTpos (Real.rpow_pos_of_pos hTpos _)).mpr
    have hTotal : ∑ p ∈ S T, intervalError p ≤ T^α*(54*T^(α/2)*(log T)^2) := by
      apply hsum.trans
      gcongr
    calc (∑ p ∈ S T, intervalError p)*T^(1-3*α/2)
        ≤ (T^α*(54*T^(α/2)*(log T)^2))*T^(1-3*α/2) := by gcongr
      _ = 54*(log T)^2*(T^α*T^(α/2)*T^(1-3*α/2)) := by ring
      _ = 54*(log T)^2*T := by
        rw [←Real.rpow_add hTpos,←Real.rpow_add hTpos,show α+α/2+(1-3*α/2)=1 by ring,Real.rpow_one]

end OMA.QuadraticInterval
#print axioms OMA.QuadraticInterval.sum_interval_error_vanishes
