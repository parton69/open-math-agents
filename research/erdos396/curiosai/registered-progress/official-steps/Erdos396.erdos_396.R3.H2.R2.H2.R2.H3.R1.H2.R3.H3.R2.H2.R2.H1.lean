import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2

-- Credit: @parton69.
-- Lead agent: Codex (gpt-6.2-astra). Auxiliary agent: Codex (gpt-6.2-sol).
-- Parent carry-count formulation: @weed1231, #75167.

/-!
A carry is determined by the remainder after truncating at a power of the base.
Above the valuation, the truncation keeps the cofactor remainder and the offset.
Splitting the offset term at one unit of the valuation gives the exact comparison.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2

private theorem offset_slack {M a b i : ℕ} (hi : i < M) :
    M * a ≤ M * b + 2 * i ↔ a ≤ b + (if M ≤ 2 * i then 1 else 0) := by
  by_cases h : M ≤ 2 * i
  · simp only [if_pos h]
    constructor
    · intro hmul
      by_contra! hlt
      have hstep := Nat.mul_le_mul_left M (show b + 2 ≤ a by omega)
      rw [mul_add] at hstep
      omega
    · intro hle
      have hstep := Nat.mul_le_mul_left M hle
      rw [mul_add, mul_one] at hstep
      omega
  · simp only [if_neg h, add_zero]
    constructor
    · intro hmul
      by_contra! hlt
      have hstep := Nat.mul_le_mul_left M (show b + 1 ≤ a by omega)
      rw [mul_add, mul_one] at hstep
      omega
    · intro hle
      have hstep := Nat.mul_le_mul_left M hle
      omega

theorem cofactor_carries : H1 := by
  intro p n i e q j hp hi he hn hj
  have hp0 : 0 < p := by omega
  have hpj : p ≤ p ^ j := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp0 (show 1 ≤ j from hj)
  have hpe : p ≤ p ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp0 (show 1 ≤ e by omega)
  have hi' : i < p ^ e := hi.trans_le hpe
  by_cases hje : j ≤ e
  · have hdiv : p ^ j ∣ p ^ e * q := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hje) q
    have hmod : n % p ^ j = i := by
      rw [hn, add_comm (p ^ e * q) i, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv,
        add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (hi.trans_le hpj)]
    rw [hmod]
    by_cases hj1 : j = 1
    · subst j
      simp [show ¬ e < 1 by omega]
    · have hp2 : 2 * p ≤ p ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul_right p hp
      have hpj' : 2 * p ≤ p ^ j := hp2.trans (Nat.pow_le_pow_right hp0 (by omega))
      simp [hj1, not_lt.mpr hje, show ¬ p ^ j ≤ 2 * i by omega]
  · have hgt : e < j := by omega
    have hj1 : j ≠ 1 := by omega
    have hpow : p ^ j = p ^ e * p ^ (j - e) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : e ≤ j)]
    have hn' : n = i + p ^ e * q := by simpa [add_comm] using hn
    have hmod : n % p ^ j = i + p ^ e * (q % p ^ (j - e)) := by
      rw [hpow, Nat.mod_mul, hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi',
        Nat.add_mul_div_left _ _ (pow_pos hp0 _), Nat.div_eq_of_lt hi', zero_add]
    have hreshape : 2 * (i + p ^ e * (q % p ^ (j - e))) =
        p ^ e * (2 * (q % p ^ (j - e))) + 2 * i := by ring
    rw [hmod]
    simp only [hpow, hreshape, hj1, false_and, false_or, hgt, true_and]
    exact offset_slack hi'

/-- Exact necessity and sufficiency of the upper-band squarefree and digit tests. -/
theorem cube_exact {p n i : ℕ} (hp : p.Prime) (hip : i < p)
    (hin : i < n) (hdiv : p ∣ n - i) (hcube : 2 * n < p ^ 3) :
    (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ↔
        ¬ p ^ 2 ∣ n - i ∧ (p ≤ 2 * i ∨ p ≤ 2 * (((n - i) / p) % p)) := by
  let C := (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
  let e := (n - i).factorization p
  let q := (n - i) / p ^ e
  change e ≤ C.card ↔ _
  have hm : n - i ≠ 0 := by omega
  have he : 0 < e := hp.factorization_pos_of_dvd hm hdiv
  have hpow : p ^ e ∣ n - i := (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
  have hprod : p ^ e * q = n - i := Nat.mul_div_cancel' hpow
  have hsplit : n = p ^ e * q + i := by omega
  have htest (j : ℕ) (hj : 1 ≤ j) :=
    cofactor_carries p n i e q j hp.two_le hip he hsplit hj
  have hlevel {j : ℕ} (hj : j ∈ C) : j ≤ 2 := by
    have hcarry := (Finset.mem_filter.mp hj).2
    have hle : p ^ j ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    by_contra! hgt
    have hmono : p ^ 3 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hqOne (heq : e = 1) : q = (n - i) / p := by
    unfold q
    rw [heq, pow_one]
  constructor
  · intro hcovers
    have heq : e = 1 := by
      by_contra! hne
      have hsub : C ⊆ {1} := by
        intro j hj
        have hj2 := hlevel hj
        obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hj
        rcases (htest j (Finset.mem_Ico.mp hI).1).mp hc with h | h
        · simpa using h.1
        · have := h.1
          omega
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    refine ⟨fun h => ?_, ?_⟩
    · have he' : 2 ≤ e := (hp.pow_dvd_iff_le_factorization hm).mp h
      omega
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (he.trans_le hcovers)
      obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hj
      by_cases hfirst : p ≤ 2 * i
      · exact Or.inl hfirst
      · right
        have hj2 := hlevel hj
        have hcond := (htest j (Finset.mem_Ico.mp hI).1).mp hc
        simp only [hfirst, and_false, false_or] at hcond
        have hj' : j = 2 := by have := hcond.1; omega
        have hsecond := hcond.2
        simpa [hj', heq, hfirst, hqOne heq] using hsecond
  · rintro ⟨hsq, hone | htwo⟩
    all_goals
      have heq : e = 1 := by
        have hlt : ¬ 2 ≤ e := fun h => hsq ((hp.pow_dvd_iff_le_factorization hm).mpr h)
        omega
      rw [heq]
      apply Finset.card_pos.mpr
    · exact ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr (by omega), (htest 1 (by omega)).mpr (Or.inl ⟨rfl, hone⟩)⟩⟩
    · refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_⟩⟩
      apply (htest 2 (by omega)).mpr
      refine Or.inr ⟨by omega, ?_⟩
      rw [heq, show 2 - 1 = 1 by decide, pow_one, hqOne heq]
      exact htwo.trans (Nat.le_add_right _ _)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2.H1 :=
  OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2.cofactor_carries
