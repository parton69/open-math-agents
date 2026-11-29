import Forced357
import Certified31

/-! Residual classification of the fourth prime-power component. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_fourth : siblingsReject 256 6 8 35 32 [3,5,7] [7,5,3,2] [13,19,31] = true := by decide +kernel

theorem nine_fourth_tail {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) :
    ∃ q ys, (q = 13 ∨ q = 19) ∧ componentList n = 3 :: 5 :: 7 :: q :: ys ∧
      ChildTracks 256 6 35 32 [3,5,7] [7,5,3,2] q ys := by
  have ht : Tracks 256 10 2 2 1 [] [2] (componentList n) := by
    refine ⟨initial_tail h hc,fun x hx => ?_, ?_⟩
    · exact initial_two_floor h hc hx
    · intro p hp hd
      simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]
  obtain ⟨ys,he,h3⟩ := tracks_tail_after357 ht
  obtain ⟨q,ys,rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro hh; have := h3.1.length_eq; simp_all)
  obtain ⟨hq,hnext⟩ := tracks_step h3 other_fourth
  refine ⟨q,ys,?_,he,hnext⟩
  rcases (show q=13 ∨ q=19 ∨ q=31 by simpa using hq) with (h13|h19|rfl)
  · exact Or.inl h13
  · exact Or.inr h19
  · have h31 : Tracks 256 6 32 1085 1024 [3,5,7,31] [31,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) hnext
    have hf := reject_sound h31.1 h31.2.1 h31.2.2
    simp [part9_3_5_7_31] at hf

theorem nine_forces_fourth {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) :
    ∃ q ys, (q = 13 ∨ q = 19) ∧ componentList n = 3 :: 5 :: 7 :: q :: ys := by
  obtain ⟨q,ys,hq,he,_⟩ := nine_fourth_tail h hc
  exact ⟨q,ys,hq,he⟩

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.nine_forces_fourth
