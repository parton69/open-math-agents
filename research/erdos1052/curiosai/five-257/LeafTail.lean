import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Tail estimate for roots of successor chains whose prime support is contained in {2,z}. -/
namespace OMA.UnitaryForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg tail_bound)

def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)

theorem pure_tail {z N J : ℕ} (hz : 4 ≤ z) (hN : 4 ≤ N) (hJ : 1 ≤ J) (L : Finset ℕ)
    (hge : ∀ q ∈ L, N ≤ q)
    (hl : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q + 1 = 2^k * z^j) :
    ∏ q ∈ L, B q ≤ (((N : ℚ) + 1) / (N - 3))^J * ((z : ℚ)^J / (z^J - 3)) := by
  classical
  choose! K E hK hKE using hl
  let S := L.filter (fun q => E q < J)
  let T := L.filter (fun q => ¬ E q < J)
  have hnonneg (q : ℕ) (hq : q ∈ L) : 0 ≤ B q :=
    B_nonneg (by have := hge q hq; omega)
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hT : ∏ q ∈ T, B q ≤ (z : ℚ)^J / (z^J - 3) := by
    apply zleaf_bound hz J hJ
    intro q hq
    obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
    exact ⟨K q, E q, hK q hqL, by omega, hKE q hqL⟩
  have hS : ∏ q ∈ S, B q ≤ (((N : ℚ) + 1) / (N - 3))^J := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := E) (t := Finset.range J)
       (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    calc _ ≤ ∏ _j ∈ Finset.range J, (((N : ℚ) + 1) / (N - 3)) := by
          apply Finset.prod_le_prod
          · intro j hj
            apply Finset.prod_nonneg
            intro p hp
            exact hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          · intro j hj
            apply tail_bound _ _ N rfl hN
            · intro p hp
              exact hge p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            · intro p hp q hq hpq
              obtain ⟨hpS,hpj⟩ := Finset.mem_filter.mp hp
              obtain ⟨hqS,hqj⟩ := Finset.mem_filter.mp hq
              have h1 := hKE p (Finset.mem_filter.mp hpS).1
              have h2 := hKE q (Finset.mem_filter.mp hqS).1
              rw [hpj] at h1
              rw [hqj] at h2
              have hk : K p < K q := by
                by_contra! h
                have := Nat.mul_le_mul_right (z^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
                omega
              have hh := Nat.mul_le_mul_right (z^j)
                (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk))
              rw [pow_succ, mul_right_comm, ← h1] at hh
              omega
         _ = _ := by rw [Finset.prod_const, Finset.card_range]
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => E q < J)]
  exact mul_le_mul hS hT (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp hp).1)
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

#print axioms pure_tail
end OMA.UnitaryForest
