import FullCharge
import StableConfig

/-! Monotonicity in the size of the exceptional source permits reuse of fixed finite enclosures. -/
namespace OMA.UnitaryForest.Base10

private theorem ratio_monotone {x y : ℚ} (hx : 0≤x) (hxy : x≤y) : x/(x+1)≤y/(y+1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem full_scaled_eq {f : ℚ} {e t d j : ℕ} (hd : d+j=e) (ht : t=(257^d).log2)
    (hb : (sourceOdd e:ℚ)*f=2^t*(257:ℚ)^j) :
    f=Uinf d*((257:ℚ)^e/((257:ℚ)^e+1)) := by
  have hs := congrArg (Nat.cast : ℕ → ℚ) (sourceOdd_twice e)
  push_cast at hs
  have hz : (257:ℚ)^e=(257:ℚ)^d*257^j := by rw [←hd,pow_add]
  have hpos : (257:ℚ)^e+1≠0 := by positivity
  unfold Uinf
  push_cast
  rw [←ht,pow_succ]
  field_simp
  calc
    f*(257:ℚ)^d*((257:ℚ)^e+1) = ((sourceOdd e:ℚ)*f)*2*257^d := by rw [show (257:ℚ)^e+1=2*sourceOdd e by linarith];ring
    _ = _ := by rw [hb,hz];ring

set_option maxRecDepth 8192 in
theorem full_interval {f : ℚ} {e t d j : ℕ} (he : 1024≤e)
    (hd : d+j=e) (ht : t=(257^d).log2) (hb : (sourceOdd e:ℚ)*f=2^t*(257:ℚ)^j) :
    f≤Uinf d ∧ (d≤1024 → U d≤f) := by
  have hf := full_scaled_eq hd ht hb
  have u0 : 0≤Uinf d := by unfold Uinf;positivity
  have ye : 0 < (257:ℚ)^e := by positivity
  constructor
  · rw [hf]
    exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) u0).trans_eq (mul_one _)
  · intro dd
    have he0 : d+(1024-d)=1024 := by omega
    have h0 : (sourceOdd 1024:ℚ)* U d=2^t*(257:ℚ)^(1024-d) := by
      have hn : (M:ℚ)≠0 := by exact_mod_cast (by decide : M≠0)
      change (M:ℚ)*((((2^(257^d).log2*257^(1024-d):ℕ):ℚ))/(M:ℚ))=_
      rw [ht]
      push_cast
      field_simp
    have hl := full_scaled_eq he0 ht h0
    rw [hl,hf]
    apply mul_le_mul_of_nonneg_left _ u0
    exact ratio_monotone (by positivity) (pow_le_pow_right₀ (by norm_num) he)

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.full_interval
