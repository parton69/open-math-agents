import ColorArithmetic

namespace OMA.UnitaryForest.Base10

def deficits (x y : List ℕ) : List ℕ :=
  (List.range' 1 1024).filter (fun d => decide (score x≤U d ∧ U d*score y<2))

theorem mem_deficits {d : ℕ} {x y : List ℕ} (hd : 1≤d) (he : d≤1024)
    (hx : score x≤U d) (hy : U d*score y<2) : d∈deficits x y := by
  simp only [deficits,List.mem_filter,decide_eq_true_eq]
  exact ⟨List.mem_range'_1.mpr ⟨hd,by omega⟩,hx,hy⟩

end OMA.UnitaryForest.Base10
