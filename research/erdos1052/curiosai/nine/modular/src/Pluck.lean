import SemanticSplit
/-! Removing a forced component without assuming it comes next in increasing order. -/
namespace OMA.ComponentSearch

theorem tail_remove {k lo P Q z P' Q' g : ℕ} {used xs : List ℕ}
    (h : Tail (k+1) lo P Q used xs) (hz : z ∈ xs) (hg : 0 < g)
    (hp : P*z = P'*g) (hq : Q*(z+1) = Q'*g) :
    Tail k lo P' Q' (used++[z.minFac]) (xs.erase z) := by
  have he := List.perm_cons_erase hz
  have hm := (he.map Nat.minFac).append_left used
  have ho := h.ordered.sublist (show (xs.erase z).Sublist xs from List.erase_sublist)
  refine ⟨ho,?_,fun y hy => h.floor y (List.mem_of_mem_erase hy),
    fun y hy => h.powers y (List.mem_of_mem_erase hy),?_,?_,?_⟩
  · have hl := he.length_eq
    have hk := h.length_eq
    simp only [List.length_cons] at hl
    omega
  · simpa [List.append_assoc] using hm.nodup_iff.mp h.distinct
  · simpa [List.append_assoc] using hm.mem_iff.mp h.two
  · have hb := h.balance
    rw [(he.map (·+1)).prod_eq,he.prod_eq] at hb
    simp only [List.map_cons,List.prod_cons,← Nat.mul_assoc,hp,hq] at hb
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa only [Nat.mul_left_comm, Nat.mul_assoc,
      Nat.mul_comm] using hb)

theorem tail_remove_reduced {k lo P Q z : ℕ} {used xs : List ℕ}
    (h : Tail (k+1) lo P Q used xs) (hz : z ∈ xs) (hq : 0<Q) :
    let g := (P*z).gcd (Q*(z+1))
    Tail k lo (P*z/g) (Q*(z+1)/g) (used++[z.minFac]) (xs.erase z) := by
  dsimp only
  apply tail_remove (g := (P*z).gcd (Q*(z+1))) h hz (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hq (Nat.succ_pos z)))
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.tail_remove_reduced
