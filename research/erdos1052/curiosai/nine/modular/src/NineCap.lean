import Fourth
import ResidualCap

/-! A uniform explicit two-adic bound for either surviving component prefix. -/
namespace OMA.ComponentSearch

theorem nine_vtwo_cap {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) :
    ∃ q ys, componentList n = 3 :: 5 :: 7 :: q :: ys ∧
      ((q = 13 ∧ n.factorization 2 ≤ 264) ∨ (q = 19 ∧ n.factorization 2 ≤ 296)) := by
  obtain ⟨q,ys,hq,he,ht⟩ := nine_fourth_tail h hc
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have hm : 2 ^ n.factorization 2 ∈ componentList n :=
    mem_componentList.mpr ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩,rfl⟩
  have ha : 19 < 2 ^ n.factorization 2 := by
    have := lower_bound_two h hc
    exact lt_of_lt_of_le (by decide : 19 < 2^8) (Nat.pow_le_pow_right (by decide) this)
  have hy : 2 ^ n.factorization 2 ∈ ys := by
    rw [he] at hm
    simp only [List.mem_cons] at hm
    rcases hm with h3|h5|h7|hq'|hy <;> first | exact hy | omega
  refine ⟨q,ys,he,?_⟩
  rcases hq with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    have hn : Tracks 256 6 14 65 64 [3,5,7,13] [13,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hb := residualCap_bound hn.1 (by decide) (Nat.le_refl 64) _ hy
    have hu : residualCap 6 64 < 2^265 := by decide +kernel
    have hv := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hb.trans_lt hu)
    omega
  · right
    refine ⟨rfl,?_⟩
    have hn : Tracks 256 6 20 133 128 [3,5,7,19] [19,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hb := residualCap_bound hn.1 (by decide) (Nat.le_refl 128) _ hy
    have hu : residualCap 6 128 < 2^297 := by decide +kernel
    have hv := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hb.trans_lt hu)
    omega

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.nine_vtwo_cap
