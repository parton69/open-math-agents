import Concentrated
import BudgetForce

/-! Separating the exact product of the optional components from the compulsory weights. -/
namespace OMA.ComponentSearch
open Finset

def selected (L : List ℕ) (F : Finset ℕ) := L.filter fun x => x.minFac ∈ F

theorem bases_selected {L : List ℕ} {F : Finset ℕ} (hF : F⊆bases L) :
    bases (selected L F)=F := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro hp
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hF hp))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true (he ▸ hp)⟩,he⟩)

theorem Tail.optional_balance {k lo P Q : ℕ} {L used : List ℕ} (h : Tail k lo P Q used L)
    (F : Finset ℕ) (w : ℕ → ℕ) (hF : F ⊆ bases L)
    (hw : ∀ x∈L,x.minFac∈F → w x.minFac≤x) :
    (P*(∏p∈F,w p))*(optional L F).prod ≤
    (Q*(∏p∈F,(w p+1)))*((optional L F).map (·+1)).prod := by
  let S := selected L F
  let O := optional L F
  have hb : bases S = F := bases_selected hF
  have hs : S.Sublist L := List.filter_sublist
  have hn := (List.nodup_append.mp h.distinct).2.1.sublist (hs.map Nat.minFac)
  have hl : S.length=F.card := by
    rw [←hb]
    simpa [bases] using (List.toFinset_card_of_nodup hn).symm
  have hwg := weightedRatio (lo:=1) w S F hb.ge hn
    (fun x hx => (h.powers x (hs.subset hx)).one_lt.le)
    (fun x hx hxF => hw x (hs.subset hx) hxF)
  rw [hl] at hwg
  simp only [Nat.sub_self,pow_zero,mul_one] at hwg
  have hprod : S.prod*O.prod=L.prod := by
    simpa [S,O,selected,optional] using List.prod_map_filter_mul_prod_map_filter_not (fun x : ℕ => x.minFac∈F) id L
  have hsucc : (S.map (·+1)).prod*(O.map (·+1)).prod=(L.map (·+1)).prod := by
    simpa [S,O,selected,optional] using List.prod_map_filter_mul_prod_map_filter_not (fun x : ℕ => x.minFac∈F) (fun x => x+1) L
  have hsp : 0 < S.prod := List.prod_pos fun x hx => (h.powers x (hs.subset hx)).one_lt.trans' (by decide)
  apply Nat.le_of_mul_le_mul_left _ hsp
  change S.prod*((P*∏p∈F,w p)*O.prod) ≤ S.prod*((Q*∏p∈F,(w p+1))*(O.map (·+1)).prod)
  calc
    _ = (P*L.prod)*(∏p∈F,w p) := by rw [←hprod]; ring
    _ = (Q*(L.map (·+1)).prod)*(∏p∈F,w p) := by rw [←h.balance]
    _ = (Q*(O.map (·+1)).prod)*((S.map (·+1)).prod*(∏p∈F,w p)) := by rw [←hsucc];ring
    _ ≤ (Q*(O.map (·+1)).prod)*(S.prod*(∏p∈F,(w p+1))) := Nat.mul_le_mul_left _ hwg
    _ = _ := by ring

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.Tail.optional_balance
