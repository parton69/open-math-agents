import ConcentratedBounds

/-! Recover the entire outstanding two-adic charge on the optional successors. -/
namespace OMA.ComponentSearch
open Finset

theorem Tail.optional_two_power {k lo P Q A : ℕ} {L used : List ℕ} (h : Tail k lo P Q used L)
    (hp : P≠0) (hq : Q≠0) (hu : ∀x∈L,x.minFac=2 → 2^A≤x)
    {F : Finset ℕ} (hF : F⊆bases L) :
    2^(padicValNat 2 P + (if 2∈used then 0 else A) -
      (padicValNat 2 Q+∑p∈F,baseCost p)) ≤ ((optional L F).map (·+1)).prod := by
  let S := selected L F
  let O := optional L F
  have hb : bases S=F := bases_selected hF
  have hs : S.Sublist L := List.filter_sublist
  have hn := (List.nodup_append.mp h.distinct).2.1.sublist (hs.map Nat.minFac)
  have hupp := sum_budget_upper (fun x hx => h.powers x (hs.subset hx)) hn hb.ge (t:=0) (by
    intro x hx hout
    exact (hout (of_decide_eq_true (List.mem_filter.mp hx).2)).elim)
  simp only [Nat.mul_zero,zero_add] at hupp
  have he := tail_even_input h hp hq hu
  have hsum : (S.map succCost).sum+(O.map succCost).sum=(L.map succCost).sum := by
    simpa [S,O,selected,optional] using List.sum_map_filter_add_sum_map_filter_not (fun x : ℕ => x.minFac∈F) succCost L
  rw [←hsum] at he
  have hh : padicValNat 2 P+(if 2∈used then 0 else A)-(padicValNat 2 Q+∑p∈F,baseCost p)
      ≤ (O.map succCost).sum := by omega
  rw [←sum_succCosts] at hh
  have hpos : 0 < (O.map (·+1)).prod := List.prod_pos (by
    intro y hy; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy; omega)
  exact (Nat.pow_le_pow_right (n:=2) (by decide) hh).trans
    (Nat.le_of_dvd hpos (pow_padicValNat_dvd (p:=2) (n:=(O.map (·+1)).prod)))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.Tail.optional_two_power
