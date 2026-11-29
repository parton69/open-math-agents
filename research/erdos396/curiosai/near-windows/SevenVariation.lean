import Mathlib

namespace OMA.SevenVariation

/-- Five times the integer dual weight for a medium count m and the
presence l (zero or one) of a giant prime. -/
def score (m l : ℤ) : ℤ :=
  if 2 ≤ m+l then 5*(m+l)-3*l else if 0 < m then 1 else 0

set_option maxHeartbeats 3500000 in
/-- A pointwise inequality before any hypotheses about prime densities.
The last correction rewards two smooth sites with at least one missing
medium prime each. -/
theorem variation_dual (m n l k : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hl : l=0 ∨ l=1) (hk : k=0 ∨ k=1) :
    score m l + score n k + (if l ≠ k then 3 else 0) -
      6*(m*n) - 4*(m*k+n*l) +
      (if l=0 ∧ k=0 ∧ 1 ≤ m ∧ 1 ≤ n then 4 else 0) ≤
    5*|m+l-(n+k)| := by
  have hmul : 2 ≤ m → 2 ≤ n → 2*m+2*n-4 ≤ m*n := by
    intro h j
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)]
  have hmc : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  have hnc : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  rw [abs_eq_max_neg]
  rcases hl with rfl | rfl <;> rcases hk with rfl | rfl <;>
    rcases hmc with rfl | rfl | hmc <;> rcases hnc with rfl | rfl | hnc
  all_goals unfold score
  all_goals try have hmnp := hmul (by omega) (by omega)
  all_goals first | positivity | (split_ifs <;> simp_all <;> omega)

end OMA.SevenVariation

#print axioms OMA.SevenVariation.variation_dual
