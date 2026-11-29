import ColoredReplay

/-! Quantization of the total dyadic charge of the fixed 257^1024 source forest. -/
namespace OMA.UnitaryForest.Base10

def M : ℕ := (257^1024+1)/2

def U (d : ℕ) : ℚ := ((2^((257^d).log2)*257^(1024-d) : ℕ) : ℚ) / M

abbrev K : ℚ := (10^16+1)/10^16

abbrev mass (P : Finset ℕ) : ℚ := ∏ p∈P,weight p

theorem mass_one (P : Finset ℕ) : 1≤ mass P :=
  Finset.one_le_prod fun p _ => by unfold weight; exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 8192 in
theorem charge_deficit {t j : ℕ} (ht : 0<t)
    (lo : M≤2^t*257^j) (hi : 2^t*257^j<2*M) :
    ∃ d, 1≤d ∧ d≤1024 ∧ j=1024-d ∧ t=(257^d).log2 := by
  have hM : 2*M=257^1024+1 := by decide
  have h2 : 2≤2^t := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ht
  have h2j := Nat.mul_le_mul_right (257^j) h2
  have hj : j<1024 := by
    by_contra! h
    have he := Nat.pow_le_pow_right (n:=257) (by decide) h
    omega
  let d := 1024-j
  have hd : d+j=1024 := by dsimp [d];omega
  have hdpos : 1≤d := by dsimp [d];omega
  refine ⟨d,hdpos,by omega,by omega,?_⟩
  have heq : 257^1024=257^d*257^j := by rw [←hd,pow_add]
  have hl : 2^t*257^j≤257^d*257^j := by omega
  have hu : 257^d*257^j<2^(t+1)*257^j := by rw [pow_succ];nlinarith only [lo,hM,heq]
  have hp : 0<257^j := pow_pos (by decide) _
  rw [Nat.log2_eq_log_two]
  exact ((Nat.log_eq_iff (Or.inr ⟨by decide,pow_ne_zero _ (by decide)⟩)).mpr
    ⟨Nat.le_of_mul_le_mul_right hl hp,Nat.lt_of_mul_lt_mul_right hu⟩).symm

set_option maxRecDepth 8192 in
theorem ratio_of_charge {F G : Finset ℕ} {t j : ℕ} (ht : 0<t)
    (bal : mass F*(M:ℚ)=(2^t*257^j : ℕ))
    (high : mass F*mass G<2) : ∃ d, 1≤d ∧ d≤1024 ∧ mass F=U d := by
  have hM : 0<(M:ℚ) := by exact_mod_cast (by decide : 0<M)
  have hF := mass_one F
  have hF2 : mass F<2 := by
    calc mass F = mass F*1 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mass_one G) (by linarith)
         _ < _ := high
  have hlo := mul_le_mul_of_nonneg_right hF hM.le
  rw [one_mul,bal] at hlo
  have hhi := mul_lt_mul_of_pos_right hF2 hM
  rw [bal] at hhi
  obtain ⟨d,hd,he,hj,ht'⟩ := charge_deficit ht (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  refine ⟨d,hd,he,?_⟩
  apply (eq_div_iff hM.ne').mpr
  simpa only [hj,ht'] using bal

theorem evidence_left {F : Finset ℕ} {d l h : ℕ} (C : Ctx F 257)
    (had : ∀ p∈F,(decide (p≤5) || decide (p%3=1))=true) (massF : mass F=U d)
    (bounds : 0 < (l/10^24:ℚ) ∧ (l/10^24:ℚ)≤U d ∧ U d<(h/10^24:ℚ)) :
    ColorEvidence F (l/10^24) (h/10^24)  := by
  refine ⟨C,?_,?_,bounds.1,had⟩
  · change (l/10^24:ℚ)≤ mass F
    rw [massF]
    exact bounds.2.1
  · change mass F<(h/10^24:ℚ)
    rw [massF]
    exact bounds.2.2

theorem evidence_right {F G : Finset ℕ} {d l h : ℕ} (C : Ctx G 257)
    (had : ∀p∈G,(decide (p≤5) || decide (p%3=1))=true) (massF : mass F=U d)
    (lo : 2≤K*(mass F*mass G)) (hi : mass F*mass G<2)
    (bounds : 0 < (l/10^24:ℚ) ∧ (l/10^24:ℚ)≤2/(K*U d) ∧ 2/U d≤(h/10^24:ℚ)) :
    ColorEvidence G (l/10^24) (h/10^24) := by
  rw [massF] at lo hi
  have hU : 0<U d := by rw [←massF]; linarith [mass_one F]
  have hK : 0<K := by norm_num
  have hlo : 2/(K*U d)≤ mass G := (div_le_iff₀ (mul_pos hK hU)).mpr (by linarith only [lo])
  have hhi : mass G<2/U d := (lt_div_iff₀ hU).mpr (by linarith only [hi])
  exact ⟨C,bounds.2.1.trans hlo,hhi.trans_le bounds.2.2,bounds.1,had⟩

end OMA.UnitaryForest.Base10
