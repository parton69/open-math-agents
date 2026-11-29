import Mathlib

/-! Deterministic lower sieve inequalities for the original consecutive-window prime tests. -/

namespace OMA.MediumSieve

open Finset

/-- Lower bound for the empty bad-prime count from its first three factorial moments. -/
theorem cubic_lower (z : ℕ) :
    12 - 12*(z:ℤ) + 5*z*(z-1) - z*(z-1)*(z-2) ≤ if z=0 then 12 else 0 := by
  by_cases h : z ≤ 4
  · interval_cases z <;> norm_num
  · have h1 : (0:ℤ) ≤ (z:ℤ)-1 := by omega
    have h3 : (0:ℤ) ≤ (z:ℤ)-3 := by omega
    have h4 : (0:ℤ) ≤ (z:ℤ)-4 := by omega
    rw [if_neg (by omega)]
    nlinarith [mul_nonneg (mul_nonneg h1 h3) h4]

/-- Choose any decreasing pairs of a finite set of ordered bad prime bases. The
sieve counts each chosen pair once and subtracts one per smaller third prime. -/
theorem ordered_pairs_lower (S : Finset ℕ) (select : ℕ → ℕ → Prop)
    [DecidableRel select] :
    1 - (S.card:ℤ) +
        ∑ q ∈ S, (((S.filter fun p => q<p ∧ select p q).card:ℤ) *
          (1-((S.filter fun r => r<q).card:ℤ))) ≤
      if S=∅ then 1 else 0 := by
  classical
  by_cases hs : S.Nonempty
  · rw [if_neg hs.ne_empty]
    let m := S.min' hs
    have hm : m ∈ S := S.min'_mem hs
    have hmle (q : ℕ) (hq : q ∈ S) : m ≤ q := S.min'_le q hq
    have cardm : (S.filter fun p => m<p ∧ select p m).card ≤ S.card-1 := by
      rw [←Finset.card_erase_of_mem hm]
      apply Finset.card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp, hmp, _⟩
      exact Finset.mem_erase.mpr ⟨by omega, hp⟩
    have dominate : (∑ q ∈ S, (((S.filter fun p => q<p ∧ select p q).card:ℤ) *
        (1-((S.filter fun r => r<q).card:ℤ)))) ≤
        ∑ q ∈ S, if q=m then (S.card:ℤ)-1 else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      split_ifs with he
      · subst q
        have pos : 0 < S.card := Finset.card_pos.mpr hs
        have hcast : ((S.filter fun p => m<p ∧ select p m).card:ℤ) ≤ S.card-1 := by omega
        have hempty : (S.filter fun r => r < m)=∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro r hr
          exact not_lt_of_ge (hmle r hr)
        simpa [hempty] using hcast
      · have ltq : m<q := lt_of_le_of_ne (hmle q hq) (Ne.symm he)
        have pos : 0 < (S.filter fun r => r<q).card :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, ltq⟩⟩
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    simp [hm] at dominate
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end OMA.MediumSieve

#print axioms OMA.MediumSieve.cubic_lower
#print axioms OMA.MediumSieve.ordered_pairs_lower
