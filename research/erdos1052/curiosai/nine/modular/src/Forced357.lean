import SemanticSplit
import Certified37

/-! The components 3, 5, and 7 must occur to the first power in the nine-odd-component case. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_first : siblingsReject 256 9 2 2 1 [] [2] [3] = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_second : siblingsReject 256 8 4 3 2 [3] [3,2] [5,7] = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_third : siblingsReject 256 7 6 5 4 [3,5] [5,3,2] [7] = true := by decide +kernel

theorem tracks_tail_after357 {xs : List ℕ} (h : Tracks 256 10 2 2 1 [] [2] xs) :
    ∃ ys, xs = 3 :: 5 :: 7 :: ys ∧ Tracks 256 7 8 35 32 [3,5,7] [7,5,3,2] ys := by
  obtain ⟨a,xs,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro hh; have := h.1.length_eq; simp_all)
  obtain ⟨ha,hx⟩ := tracks_step h other_first
  have ha3 : a = 3 := by simpa using ha
  subst a
  have h1 : Tracks 256 9 4 3 2 [3] [3,2] xs := tracks_of_child_state (by decide +kernel) hx
  obtain ⟨b,xs,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro hh; have := h1.1.length_eq; simp_all)
  obtain ⟨hb,hx⟩ := tracks_step h1 other_second
  have hb5 : b = 5 := by
    rcases (show b=5 ∨ b=7 by simpa using hb) with h5 | rfl
    · exact h5
    · have h7 : Tracks 256 8 8 21 16 [3,7] [7,3,2] xs :=
        tracks_of_child_state (by decide +kernel) hx
      have hf := reject_sound h7.1 h7.2.1 h7.2.2
      simp [part9_3_7] at hf
  subst b
  have h2 : Tracks 256 8 6 5 4 [3,5] [5,3,2] xs := tracks_of_child_state (by decide +kernel) hx
  obtain ⟨c,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro hh; have := h2.1.length_eq; simp_all)
  obtain ⟨hc,hx⟩ := tracks_step h2 other_third
  have hc7 : c=7 := by simpa using hc
  subst c
  exact ⟨ys,rfl,tracks_of_child_state (by decide +kernel) hx⟩

theorem nine_forces_357 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) : ∃ ys, componentList n = 3 :: 5 :: 7 :: ys := by
  suffices ht : Tracks 256 10 2 2 1 [] [2] (componentList n) by
    obtain ⟨ys,he,_⟩ := tracks_tail_after357 ht
    exact ⟨ys,he⟩
  refine ⟨initial_tail h hc,fun x hx => ?_, ?_⟩
  · exact initial_two_floor h hc hx
  · intro p hp hd
    simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.nine_forces_357
