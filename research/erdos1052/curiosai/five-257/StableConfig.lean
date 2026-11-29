import Base10BandMembership

/-! Geometric data of the two successor forests, independent of their seed size. -/
namespace OMA.UnitaryForest.Base10

def Uinf (d : ℕ) : ℚ := ((2^((257^d).log2+1):ℕ):ℚ)/(257^d:ℕ)

structure StableConfig (P F G : Finset ℕ) : Prop where
  ctx : Ctx P 257
  left : Ctx F 257
  right : Ctx G 257
  disjoint : Disjoint F G
  union_eq : F∪G=P
  same : ∀r∈P,∀p∈P,p∣r+1 → (r∈F ↔ p∈F)
  eligible : ∀p∈P,(decide (p≤5) || decide (p%3=1))=true
  lower : 2≤K*(mass F*mass G)
  upper : mass F*mass G<2

theorem StableConfig.lsub {P F G : Finset ℕ} (C : StableConfig P F G) : F⊆P := by rw [←C.union_eq];exact Finset.subset_union_left
theorem StableConfig.rsub {P F G : Finset ℕ} (C : StableConfig P F G) : G⊆P := by rw [←C.union_eq];exact Finset.subset_union_right

theorem StableConfig.sides {P F G : Finset ℕ} (C : StableConfig P F G) {p : ℕ} (hp:p∈P) : p∈F ∨ p∈G := by
  rw [←C.union_eq] at hp
  exact Finset.mem_union.mp hp

theorem StableConfig.gap {P F G : Finset ℕ} (C : StableConfig P F G) {x : List ℕ} {N : ℕ}
    (sx : ∀p∈x,p∈P) (nd : x.Nodup) (chk : jumpOk x N=true) : St P x N := by
  have hi : mass P<2 := by
    rw [←C.union_eq,mass,Finset.prod_union C.disjoint]
    exact C.upper
  exact jump C.ctx hi (N:=2) ⟨sx,nd,fun p hp hlt => by have := (C.ctx.primes p hp).1.two_le;omega⟩ chk

theorem StableConfig.split_st {P F G : Finset ℕ} (C : StableConfig P F G) {x y all : List ℕ} {N : ℕ}
    (S : St P all N) (sx : ∀p∈x,p∈F) (sy : ∀p∈y,p∈G) (nx : x.Nodup) (ny : y.Nodup)
    (cover : ∀p∈all,p∈x ∨ p∈y) : St F x N ∧ St G y N := by
  constructor
  · refine ⟨sx,nx,fun p hp hlt => ?_⟩
    rcases cover p (S.complete p (C.lsub hp) hlt) with hx | hy
    · exact hx
    · exact (Finset.disjoint_left.mp C.disjoint hp (sy p hy)).elim
  · refine ⟨sy,ny,fun p hp hlt => ?_⟩
    rcases cover p (S.complete p (C.rsub hp) hlt) with hx | hy
    · exact (Finset.disjoint_left.mp C.disjoint (sx p hx) hp).elim
    · exact hy

theorem StableConfig.monochromatic {P F G : Finset ℕ} (C : StableConfig P F G) {g : List ℕ} {r : ℕ}
    (known : ∀p∈g,p∈P) (link : ∀p∈g,p∈F ↔ r∈F) :
    (∀p∈g,p∈F) ∨ (∀p∈g,p∈G) := by
  by_cases h : r∈F
  · exact Or.inl fun p hp => (link p hp).mpr h
  · exact Or.inr fun p hp => (C.sides (known p hp)).resolve_left fun hf => h ((link p hp).mp hf)

theorem rounded_mass {x y : List ℕ} {l : ℕ} {u : ℚ} (sx : ∀p∈x,0<p) (sy : ∀p∈y,0<p)
    (h : (l:ℚ)/10^24≤ u ∧ u<((l:ℚ)+1)/10^24) (hx : score x≤ u) (hy : u*score y<2) :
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


theorem stable_left {F : Finset ℕ} {d l h : ℕ} (C : Ctx F 257)
    (had : ∀p∈F,(decide (p≤5) || decide (p%3=1))=true)
    (band : U d≤ mass F ∧ mass F≤ Uinf d)
    (bounds : 0<(l/10^24:ℚ) ∧ (l/10^24:ℚ)≤ U d ∧ Uinf d<(h/10^24:ℚ)) :
    ColorEvidence F (l/10^24) (h/10^24) :=
  ⟨C,bounds.2.1.trans band.1,band.2.trans_lt bounds.2.2,bounds.1,had⟩

theorem stable_right {F G : Finset ℕ} {d l h : ℕ} (C : Ctx G 257)
    (had : ∀p∈G,(decide (p≤5) || decide (p%3=1))=true)
    (band : U d≤ mass F ∧ mass F≤ Uinf d)
    (lo : 2≤K*(mass F*mass G)) (hi : mass F*mass G<2)
    (bounds : 0<(l/10^24:ℚ) ∧ (l/10^24:ℚ)≤2/(K*Uinf d) ∧ 2/U d≤(h/10^24:ℚ))
    (pos : 0<U d) : ColorEvidence G (l/10^24) (h/10^24) := by
  have pF : 0< mass F := pos.trans_le band.1
  have pG := mass_one G
  have pK : 0<K := by norm_num
  have lower : 2/(K*Uinf d)≤ mass G := by
    apply (div_le_iff₀ (mul_pos pK (pF.trans_le band.2))).mpr
    have h := mul_le_mul_of_nonneg_right band.2 (by linarith : 0≤ mass G)
    linarith only [lo,mul_le_mul_of_nonneg_left h pK.le]
  have upper : mass G<2/U d := by
    apply (lt_div_iff₀ pos).mpr
    have h := mul_le_mul_of_nonneg_right band.1 (by linarith : 0≤ mass G)
    linarith only [h,hi]
  exact ⟨C,bounds.2.1.trans lower,upper.trans_le bounds.2.2,bounds.1,had⟩

end OMA.UnitaryForest.Base10
