import SeedBlocks

/-! Finite certificate interface for the two surviving nine-component prefixes. -/
namespace OMA.ComponentSearch

def seedObstructions (q P Q upper : ℕ) : Prop :=
  ∀ a, 8 ≤ a → a ≤ upper →
    ∃ (hs : List ℕ × List ℕ) (guess : ℕ → ℕ → ℕ → ℕ → ℕ),
      primeList hs.1 ∧ seedCheck guess q P Q a hs = true

theorem no_nine_of_seedObstructions (h13 : seedObstructions 13 65 64 264)
    (h19 : seedObstructions 19 133 128 296) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≠ 9 := by
  intro hc
  obtain ⟨q,ys,hq,he,ht⟩ := nine_fourth_tail h hc
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  let a := n.factorization 2
  have ha : 8 ≤ a := lower_bound_two h hc
  have hm : 2^a ∈ componentList n :=
    mem_componentList.mpr ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩,rfl⟩
  have hbig : 19 < 2^a := lt_of_lt_of_le (by decide : 19 < 2^8) (Nat.pow_le_pow_right (by decide) ha)
  have hz : 2^a ∈ ys := by
    rw [he] at hm
    simp only [List.mem_cons] at hm
    rcases hm with h3|h5|h7|hq'|hy <;> first | exact hy | omega
  obtain ⟨q',zs,hh,hcap⟩ := nine_vtwo_cap h hc
  rw [he] at hh
  simp only [List.cons.injEq,true_and] at hh
  obtain ⟨rfl,rfl⟩ := hh
  rcases hq with rfl|rfl
  · have hn : Tracks 256 6 14 65 64 [3,5,7,13] [13,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hbound : a≤264 := by simpa [a] using hcap
    obtain ⟨hs,guess,hprime,hcheck⟩ := h13 a ha hbound
    have hP (p : ℕ) (hp : p.Prime) (hd : p ∣ 65) : p ∈ [3,5,7,13] := by
      change p ∣ 5*13 at hd
      rcases hp.dvd_mul.mp hd with hs|hs
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hs]
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hs]
    have hf := seedCheck_false (guess := guess) hn.1 hz (by omega) (by decide) (by decide) hprime hP
    exact Bool.noConfusion (hcheck.symm.trans hf)
  · have hn : Tracks 256 6 20 133 128 [3,5,7,19] [19,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hbound : a≤296 := by simpa [a] using hcap
    obtain ⟨hs,guess,hprime,hcheck⟩ := h19 a ha hbound
    have hP (p : ℕ) (hp : p.Prime) (hd : p ∣ 133) : p ∈ [3,5,7,19] := by
      change p ∣ 7*19 at hd
      rcases hp.dvd_mul.mp hd with hs|hs
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hs]
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp hs]
    have hf := seedCheck_false (guess := guess) hn.1 hz (by omega) (by decide) (by decide) hprime hP
    exact Bool.noConfusion (hcheck.symm.trans hf)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.no_nine_of_seedObstructions
