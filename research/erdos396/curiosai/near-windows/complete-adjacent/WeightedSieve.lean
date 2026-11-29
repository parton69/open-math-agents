import Mathlib

/-! A finite counting inequality for the two selected prime factors. -/
namespace CurioSAI.CompletePair
open Finset

theorem excess_pairs (k : ℕ) (hk : k ≤ 12) : k.choose 2 ≤ 3 + 3*k.choose 4 := by
  interval_cases k <;> decide

/-- Slice out two successful sites with the two-tag weight, paying all counts exactly. -/
theorem weighted_sieve (k missingOther missingAnchor : ℕ) (hk : k ≤ 12)
    (smooth : Prop) [Decidable smooth] :
    (if smooth then ((k.choose 2 : ℕ) : ℤ) else 0) -
      (k.choose 2 : ℤ)*missingOther - (k.choose 2 : ℤ)*missingAnchor ≤
    (if smooth ∧ missingOther=0 ∧ missingAnchor=0 then 3 else 0) +
      3*(k.choose 4 : ℤ) := by
  have hx : (k.choose 2 : ℤ) ≤ 3 + 3*(k.choose 4 : ℤ) := by exact_mod_cast excess_pairs k hk
  have z : (0:ℤ) ≤ k.choose 2 := by positivity
  have q : (0:ℤ) ≤ k.choose 4 := by positivity
  have a : (0:ℤ) ≤ (k.choose 2 : ℤ)*missingOther := by positivity
  have b : (0:ℤ) ≤ (k.choose 2 : ℤ)*missingAnchor := by positivity
  by_cases hs : smooth
  · by_cases h₁ : missingOther = 0
    · by_cases h₂ : missingAnchor = 0
      · simpa [hs,h₁,h₂] using hx
      · have t : (1:ℤ) ≤ missingAnchor := by omega
        have hb := mul_le_mul_of_nonneg_left t z
        simp [hs,h₁,h₂]
        linarith
    · have t : (1:ℤ) ≤ missingOther := by omega
      have ha := mul_le_mul_of_nonneg_left t z
      simp [hs,h₁]
      linarith
  · simp [hs]
    linarith

/-- Integration of a pointwise weighted bound on an arbitrary finite sample. -/
theorem weighted_event {α : Type*} (s : Finset α) (good : α → Prop)
    [DecidablePred good] (weight error : α → ℝ)
    (h : ∀ i ∈ s, weight i ≤ (if good i then (3:ℝ) else 0)+error i) :
    (∑ i ∈ s, weight i) - (∑ i ∈ s, error i) ≤ 3*(s.filter good).card := by
  have h' := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h'
  simpa [mul_comm, nsmul_eq_mul] using (sub_le_iff_le_add.mpr h')

end CurioSAI.CompletePair
#print axioms CurioSAI.CompletePair.excess_pairs
#print axioms CurioSAI.CompletePair.weighted_sieve
#print axioms CurioSAI.CompletePair.weighted_event
