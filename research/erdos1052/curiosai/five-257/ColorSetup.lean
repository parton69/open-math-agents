import ColorClassify

/-! Slicing a globally complete initial prime prefix into its two hereditary colors. -/
namespace OMA.UnitaryForest.Base10

structure Config (P F G : Finset ℕ) : Prop where
  ctx : Ctx P 257
  left : Ctx F 257
  right : Ctx G 257
  disjoint : Disjoint F G
  union_eq : F∪G=P
  same : ∀r∈P,∀p∈P,p∣r+1 → (r∈F ↔ p∈F)
  eligible : ∀p∈P,(decide (p≤5) || decide (p%3=1))=true
  lower : 2≤K*(mass F*mass G)
  upper : mass F*mass G<2
  charge : ∃ t j : ℕ, 0<t ∧ mass F*(M:ℚ)=(2^t*257^j:ℕ)

theorem Config.lsub {P F G : Finset ℕ} (C : Config P F G) : F⊆P := by rw [←C.union_eq];exact Finset.subset_union_left
theorem Config.rsub {P F G : Finset ℕ} (C : Config P F G) : G⊆P := by rw [←C.union_eq];exact Finset.subset_union_right

theorem Config.sides {P F G : Finset ℕ} (C : Config P F G) {p : ℕ} (hp:p∈P) : p∈F ∨ p∈G := by
  rw [←C.union_eq] at hp
  exact Finset.mem_union.mp hp

theorem Config.gap {P F G : Finset ℕ} (C : Config P F G) {x : List ℕ} {N : ℕ}
    (sx : ∀p∈x,p∈P) (nd : x.Nodup) (chk : jumpOk x N=true) : St P x N := by
  have hi : mass P<2 := by
    rw [←C.union_eq,mass,Finset.prod_union C.disjoint]
    exact C.upper
  exact jump C.ctx hi (N:=2) ⟨sx,nd,fun p hp hlt => by have := (C.ctx.primes p hp).1.two_le;omega⟩ chk

theorem Config.split_st {P F G : Finset ℕ} (C : Config P F G) {x y all : List ℕ} {N : ℕ}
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

theorem Config.monochromatic {P F G : Finset ℕ} (C : Config P F G) {g : List ℕ} {r : ℕ}
    (known : ∀p∈g,p∈P) (link : ∀p∈g,p∈F ↔ r∈F) :
    (∀p∈g,p∈F) ∨ (∀p∈g,p∈G) := by
  by_cases h : r∈F
  · exact Or.inl fun p hp => (link p hp).mpr h
  · exact Or.inr fun p hp => (C.sides (known p hp)).resolve_left fun hf => h ((link p hp).mp hf)

theorem Config.viable {P F G : Finset ℕ} (C : Config P F G) {d N : ℕ} {x y : List ℕ}
    (hd : 1≤d) (he : d≤1024) (hm : mass F=U d) (sx : St F x N) (sy : St G y N) :
    d∈deficits x y := by
  apply mem_deficits hd he
  · rw [←hm]
    exact score_below sx
  · rw [←hm]
    exact (mul_le_mul_of_nonneg_left (score_below sy) (by linarith [mass_one F])).trans_lt C.upper

end OMA.UnitaryForest.Base10
