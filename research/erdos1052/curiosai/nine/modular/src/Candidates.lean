import State
import Force
import Generators

namespace OMA.ComponentSearch

open OMA.UnitarySearch

def hintRequired (Q : ℕ) (used hints : List ℕ) :=
  hints.filter fun p => (p.Prime ∧ p ∣ Q) ∨ (p = 2 ∧ 2 ∉ used)

theorem hintRequired_subset {k lo P Q : ℕ} {used hints xs : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P) (hQ : Q ≠ 0) :
    (hintRequired Q used hints).toFinset ⊆ bases xs := by
  intro p hp
  have hs := required_subset (needsTwo := decide (2 ∉ used)) hc h.balance.symm h.powers
    (by intro hn; have hh := h.two; simp_all [bases])
  apply hs
  have hf := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
  simp only [decide_eq_true_eq] at hf
  rcases hf with ⟨hpr,hd⟩ | ⟨rfl,h2⟩
  · have hm := Nat.mem_primeFactors.mpr ⟨hpr,hd,hQ⟩
    unfold required
    split <;> simp_all
  · simp [required,h2]

def candidates (k lo hi P : ℕ) (F hints : List ℕ) : List ℕ :=
  let powersOf := F.flatMap fun p => powers p lo hi
  if k ≤ F.length then powersOf
  else if k ≤ F.length+1 then powersOf ++
    ((smooth (F ++ hints.filter (fun p => p ∣ P ∧ p ∉ F)) (hi+1)).map (·-1)).filter (lo ≤ ·)
  else List.range' lo (hi+1-lo)

theorem candidates_complete {k lo hi P Q x : ℕ} {F hints used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup)
    (hsub : F.toFinset ⊆ bases (x::xs))
    (hP : P ≠ 0) (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints)
    (hu : x ≤ hi) : x ∈ candidates k lo hi P F hints := by
  have hlen : F.toFinset.card = F.length := List.toFinset_card_of_nodup hf
  have hx := h.powers x List.mem_cons_self
  have hlo := h.floor x List.mem_cons_self
  have hpow (hm : x.minFac ∈ F.toFinset) : x ∈ F.flatMap (fun p => powers p lo hi) := by
    obtain ⟨p,e,hp,he,hh⟩ := (isPrimePow_nat_iff x).mp hx
    subst x
    rw [hp.pow_minFac he.ne'] at hm
    exact List.mem_flatMap.mpr ⟨p,List.mem_toFinset.mp hm,powers_complete hp.one_lt hlo hu⟩
  unfold candidates
  split
  · exact hpow (forced_of_full hsub (by rw [h.length_eq, hlen]; assumption))
  split
  · rcases forced_or_smooth h.balance.symm (fun y hy => h.powers y (List.mem_cons_of_mem _ hy))
      hP hsub (by have := h.length_eq; simp at this; omega) with hm | ⟨hs,_⟩
    · exact List.mem_append_left _ (hpow hm)
    · apply List.mem_append_right
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨x+1, smooth_complete (by omega) (by omega) ?_,by simp⟩, by simpa⟩
      intro r hr hd
      by_cases hrF : r ∈ F
      · simp [hrF]
      · have hprime := (Finset.mem_union.mp (hs r hr hd)).resolve_right (by simpa using hrF)
        have hdP := Nat.dvd_of_mem_primeFactors hprime
        simp [hp r hr hdP,hdP,hrF]
  · simp only [List.mem_range'_1]; exact ⟨hlo, by omega⟩

end OMA.ComponentSearch
