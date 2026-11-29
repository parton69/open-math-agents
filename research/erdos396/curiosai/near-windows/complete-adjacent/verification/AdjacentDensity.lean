import ConcreteSieve
import WeightedLimits

namespace CurioSAI.AdjacentDensity

open Filter OMA.SharpAdjacent

/-- The four analytic moments refer to the explicit normalized prime-factor
counts. The finite sieve, the divisibility transfer, the certified rational
threshold, and the passage to ordinary lower density are formal conclusions. -/
theorem adjacent_density_of_moments {ρ : ℝ → ℝ} {μ θ : ℝ}
    (analytics : SharpAnalytic ρ μ θ)
    (moments : MomentBounds ρ μ θ (dyadicMean smoothTerm) (dyadicMean lowerLoss)
      (dyadicMean upperLoss) (dyadicMean excessTerm)) :
    (densityFloor : ℝ) ≤ adjacentSet.lowerDensity := by
  apply lowerDensity_of_dyads
  filter_upwards [eventual_dyadic_bound analytics moments concrete_sieve,
    eventually_ge_atTop (1 : ℕ)] with X hx hX
  have hpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have := (le_div_iff₀ hpos).mp hx.le
  linarith

theorem adjacent_density_gt_two_neg_63 {ρ : ℝ → ℝ} {μ θ : ℝ}
    (analytics : SharpAnalytic ρ μ θ)
    (moments : MomentBounds ρ μ θ (dyadicMean smoothTerm) (dyadicMean lowerLoss)
      (dyadicMean upperLoss) (dyadicMean excessTerm)) :
    (1 : ℝ)/2^63 < ({n : ℕ | 2 ≤ n ∧ n*(n-1) ∣ n.centralBinom} : Set ℕ).lowerDensity := by
  have h : (1 : ℝ)/2^63 < (densityFloor : ℝ) := by norm_num [densityFloor]
  exact h.trans_le (adjacent_density_of_moments analytics moments)

end CurioSAI.AdjacentDensity

#print axioms CurioSAI.AdjacentDensity.adjacent_density_of_moments
#print axioms CurioSAI.AdjacentDensity.adjacent_density_gt_two_neg_63
