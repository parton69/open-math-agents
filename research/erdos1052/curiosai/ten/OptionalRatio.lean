import DenominatorBound

/-! Conservative abundance bounds with one additional large optional component. -/
namespace OMA.ComponentSearch
open Finset

theorem Tail.optional_bound {k lo P Q B : ℕ} {L used : List ℕ} (h : Tail k lo P Q used L)
    (F : Finset ℕ) (w : ℕ → ℕ) (hF : F ⊆ bases L)
    (hw : ∀ x∈L, x.minFac∈F → w x.minFac ≤ x)
    (hlarge : ∃ x∈L, x.minFac∉F ∧ B≤x) :
    P * lo^(k-(F.card+1)) * (B*(∏ p ∈ F,w p)) ≤
      Q * (lo+1)^(k-(F.card+1)) * ((B+1)*(∏ p ∈ F,(w p+1))) := by
  obtain ⟨x,hx,hout,hB⟩ := hlarge
  let b:=x.minFac
  let w' (p : ℕ) := if p=b then B else w p
  have hb : b∈bases L := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hi : insert b F ⊆ bases L := Finset.insert_subset hb hF
  have hn := (List.nodup_append.mp h.distinct).2.1
  have H := h.forced_bound (insert b F) w' hi (fun z hz hzF => by
    by_cases he : z.minFac=b
    · have hz' : z=x := List.inj_on_of_nodup_map hn hz hx he
      simpa [w',he,hz',b] using hB
    · have hm : z.minFac∈F := (Finset.mem_insert.mp hzF).resolve_left he
      simpa [w',he] using hw z hz hm)
  have hbase : b∉F := hout
  rw [Finset.card_insert_of_notMem hbase,Finset.prod_insert hbase,Finset.prod_insert hbase] at H
  have h1 : (∏ p ∈ F,w' p)=(∏ p ∈ F,w p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hne : p≠b := by rintro rfl; contradiction
    simp [w',hne]
  have h2 : (∏ p ∈ F,(w' p+1))=(∏ p ∈ F,(w p+1)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hne : p≠b := by rintro rfl; contradiction
    simp [w',hne]
  simpa [h1,h2,w'] using H

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.Tail.optional_bound
