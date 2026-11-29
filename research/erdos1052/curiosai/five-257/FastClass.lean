import ColorArithmetic

/-! Test the charge range with integer cross-products, without rational normalization. -/
namespace OMA.UnitaryForest.Base10

def numerator (x : List ℕ) := (x.map (·+1)).prod

def coef (d : ℕ) := 2^((257^d).log2)*257^(1024-d)

def rawDeficits (x y : List ℕ) : List ℕ :=
  let k1 := numerator x*M
  let k2 := x.prod
  let k3 := numerator y
  let k4 := 2*M*y.prod
  (List.range' 1 1024).filter (fun d => let c := coef d; decide (k1≤k2*c ∧ c*k3<k4))

theorem score_cross {x : List ℕ} (hx : ∀p∈x,0<p) :
    score x*(x.prod:ℕ)=(numerator x:ℕ) := by
  induction x with
  | nil => simp [score,numerator]
  | cons a as ih =>
    have ha : 0<(a:ℚ) := by exact_mod_cast hx _ List.mem_cons_self
    have ht := ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))
    change (weight a*score as)*((a*as.prod:ℕ):ℚ)=(((a+1)*numerator as:ℕ):ℚ)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_mul_mul_comm,ht]
    unfold weight
    field_simp

set_option maxRecDepth 8192 in
theorem mem_raw {d : ℕ} {x y : List ℕ} (hd : 1≤d) (he : d≤1024)
    (xp : ∀p∈x,0<p) (yp : ∀p∈y,0<p)
    (hx : score x≤U d) (hy : U d*score y<2) : d∈rawDeficits x y := by
  simp only [rawDeficits,List.mem_filter,decide_eq_true_eq]
  refine ⟨List.mem_range'_1.mpr ⟨hd,by omega⟩,?_,?_⟩
  all_goals
    have hm : 0<(M:ℚ) := by exact_mod_cast (by decide +kernel : 0<M)
    have hc : U d*M=(coef d:ℕ) := div_mul_cancel₀ _ hm.ne'
  · have xx := score_cross xp
    have h := mul_le_mul_of_nonneg_right hx (by positivity : 0≤(x.prod:ℚ)*(M:ℚ))
    rw [←mul_assoc,xx,mul_comm (x.prod:ℚ) (M:ℚ),←mul_assoc,hc] at h
    rw [mul_comm (coef d:ℚ)] at h
    exact_mod_cast h
  · have yy := score_cross yp
    have pp : 0<(y.prod:ℚ) := by exact_mod_cast List.prod_pos yp
    have h := mul_lt_mul_of_pos_right hy (mul_pos hm pp)
    rw [mul_mul_mul_comm,hc,yy] at h
    exact_mod_cast (by linarith only [h] : (coef d:ℚ)*numerator y<2*M*y.prod)

end OMA.UnitaryForest.Base10
