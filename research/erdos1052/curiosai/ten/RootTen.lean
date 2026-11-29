import TenCut
import SearchInit

/-! Root theorem and ceiling for the residual exponent at each admissible prefix. -/
namespace OMA.ComponentSearch

theorem ten_residual {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card=10) :
    ∃ s ∈ tenStates, ∃ ys, s.tracks 512 7 ys ∧ 2^(n.factorization 2)∈ys ∧
      9≤n.factorization 2 ∧ n.factorization 2 ≤ (residualCap 7 s.den).log2 := by
  let a := n.factorization 2
  have ht : tenRoot.tracks 512 11 (componentList n) := by
    refine ⟨initial_tail h hc,fun x hx => ?_, ?_⟩
    · exact initial_two_floor h hc hx
    · intro p hp hd
      simp [tenRoot,(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have hz : 2^a ∈ componentList n :=
    mem_componentList.mpr ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩,rfl⟩
  have ha : 9≤a := lower_bound_two h hc
  have ⟨s,ys,hok,htrack,hm⟩ := cut_sound (rest:=7) (z:=2^a) (by decide)
    (Nat.pow_le_pow_right (n:=2) (by decide) ha) 4 tenRoot (componentList n) ht hz ten_cut_verified
  have hs : s∈tenStates := of_decide_eq_true hok
  have hall : tenStates.all (fun r => decide (0<r.den))=true := by decide +kernel
  have hden := of_decide_eq_true (List.all_eq_true.mp hall s hs)
  have hu := residualCap_bound htrack.1 hden (Nat.le_refl s.den) _ hm
  refine ⟨s,hs,ys,htrack,hm,ha,?_⟩
  exact Nat.le_log2 (by have hp := Nat.two_pow_pos a; omega) |>.mpr hu

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.ten_residual
