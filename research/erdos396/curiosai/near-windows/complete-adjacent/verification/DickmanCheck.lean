import DickmanRows
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.SharpAdjacent

theorem list_sum_mono {l : List ℕ} {f g : ℕ → ℝ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simpa using add_le_add (h x (by simp)) (ih (by aesop))

private theorem midpoint_mono {i : ℕ} (hi : 80 < i) {f g : ℕ → ℝ}
    (h : ∀ j < i, f j ≤ g j) : midpoint f i ≤ midpoint g i := by
  apply list_sum_mono
  intro k hk
  have hk' : k < 40 := List.mem_range.mp hk
  have hj : midIndex i k < i := by unfold midIndex; omega
  by_cases hs : midIndex i k = 80
  · by_cases he : i = 81
    · subst i
      simpa [midpointTerm, hs] using h 80 hi
    · simpa [midpointTerm, hs, he] using add_le_add (h 80 hi) (h 81 (by omega))
  · simpa [midpointTerm, hs] using add_le_add (h _ hj) (h _ hj)

private theorem trapezoid_mono {i : ℕ} (hi : 80 < i) {f g : ℕ → ℝ}
    (h : ∀ j < i, f j ≤ g j) : trapezoid f i ≤ trapezoid g i := by
  apply add_le_add (h _ (by omega))
  apply list_sum_mono
  intro k hk
  have hk' : k < 79 := List.mem_range.mp hk
  exact add_le_add (h _ (by omega)) (h _ (by omega))

private theorem midpoint_cast (f : ℕ → ℕ) (i : ℕ) :
    ((midpoint f i : ℕ) : ℝ) = midpoint (fun j => (f j : ℝ)) i := by
  simp only [midpoint, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  by_cases hs : midIndex i k = 80 <;> by_cases he : i = 81 <;>
    simp [midpointTerm, hs, he]

private theorem trapezoid_cast (f : ℕ → ℕ) (i : ℕ) :
    ((trapezoid f i : ℕ) : ℝ) = trapezoid (fun j => (f j : ℝ)) i := by
  simp [trapezoid, Nat.cast_list_sum, List.map_map, Function.comp_def]

/-- Nodal quadrature premises for a Dickman function scaled by 10^30. -/
structure NodalQuadrature (f : ℕ → ℝ) : Prop where
  initial : ∀ i ≤ 80, f i = (scale : ℝ)
  midpoint_lower : ∀ i, 80 < i → i ≤ 880 → midpoint f i ≤ (midDivisor i : ℝ) * f i
  trapezoid_upper : ∀ i, 80 < i → i ≤ 880 → (trapDivisor i : ℝ) * f i ≤ trapezoid f i

theorem nodal_bounds {f : ℕ → ℝ} (h : NodalQuadrature f)
    (i : ℕ) (hi : i ≤ 880) : (lo i : ℝ) ≤ f i ∧ f i ≤ (up i : ℝ) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have valid := check_row hi
    by_cases small : i ≤ 80
    · have eqs : lo i = scale ∧ up i = scale := by
        simpa [rowOK, small] using valid
      simp [eqs.1, eqs.2, h.initial i small]
    have big : 80 < i := by omega
    have conditions : midDivisor i * lo i ≤ midpoint lo i ∧
        trapezoid up i ≤ trapDivisor i * up i := by simpa [rowOK, small] using valid
    have low := midpoint_mono big (fun j hj => (ih j hj (by omega)).1)
    have high := trapezoid_mono big (fun j hj => (ih j hj (by omega)).2)
    have low' : (midDivisor i : ℝ) * (lo i : ℝ) ≤ (midpoint lo i : ℕ) := by
      exact_mod_cast conditions.1
    have high' : (trapezoid up i : ℕ) ≤ (trapDivisor i : ℝ) * (up i : ℝ) := by
      exact_mod_cast conditions.2
    rw [midpoint_cast] at low'
    rw [trapezoid_cast] at high'
    have mp : 0 < midDivisor i := by unfold midDivisor; split <;> omega
    have tp : 0 < trapDivisor i := by unfold trapDivisor; omega
    exact ⟨le_of_mul_le_mul_left ((low'.trans low).trans (h.midpoint_lower i big hi))
        (by exact_mod_cast mp),
      le_of_mul_le_mul_left (((h.trapezoid_upper i big hi).trans high).trans high')
        (by exact_mod_cast tp)⟩

end OMA.SharpAdjacent

#print axioms OMA.SharpAdjacent.nodal_bounds
