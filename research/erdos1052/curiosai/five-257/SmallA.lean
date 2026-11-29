import Tight

/-! The 24- and 40-exponents in the exceptional 257 case. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
set_option maxRecDepth 4096 in
theorem large_or_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) (d5 : 5∣n) : padicValNat 2 n=8 ∨ 56≤padicValNat 2 n := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have h5p : 5∈simple n 257 := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d5,hn.2.ne'⟩⟩,by decide⟩
  have hm := Nat.factorization_def n Nat.prime_two
  obtain ⟨nxt,root,uni,_,_,sq,_,_⟩ := facts hp hK bal
  by_contra! denied
  rcases (by omega : n.factorization 2=24 ∨ n.factorization 2=40) with h24 | h40
  · have hr := root 97 (by decide) (by decide) (by decide) (by rw [h24]; decide)
    exact sq 7 (by decide) (by decide) (by decide) 97 hr (by decide)
  · have hr := root 4278255361 (by norm_num) (by decide) (by decide) (by rw [h40]; decide)
    have hq := nxt 2139127681 (by norm_num) (by decide) (by decide) _ hr (by decide)
    have ht := nxt 101 (by decide) (by decide) (by decide) _ hq (by decide)
    have := uni 3 (by decide) (by decide) (by decide) 101 ht 5 h5p (by decide) (by decide)
    omega

end OMA.UnitaryForest
