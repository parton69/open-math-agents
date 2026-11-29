import ConcreteSieve
import WeightedLimits

namespace CurioSAI.AdjacentDensity

open Finset Filter OMA.SharpAdjacent

/-- The dyad is indexed by the progression parameter. Prime cutoffs use its
physical scale M*X, and the average uses the number X of sampled endpoints. -/
noncomputable def progressionMean (M b : ℕ) (f : ℕ → ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ t ∈ Ico X (2*X), f (M*X) (M*t+b)) / X

def progressionSet (M b : ℕ) : Set ℕ := {t | M*t+b ∈ adjacentSet}

instance (M b : ℕ) : DecidablePred (· ∈ progressionSet M b) :=
  fun t => inferInstanceAs (Decidable (M*t+b ∈ adjacentSet))

private theorem in_physical_dyad (M b X t : ℕ) (hb : b < M) (ht : t ∈ Ico X (2*X)) :
    M*t+b ∈ Ico (M*X) (2*(M*X)) := by
  obtain ⟨hl, hh⟩ := mem_Ico.mp ht
  refine mem_Ico.mpr ⟨(Nat.mul_le_mul_left M hl).trans (Nat.le_add_right _ _), ?_⟩
  calc
    M*t+b < M*t+M := Nat.add_lt_add_left hb _
    _ = M*(t+1) := by ring
    _ ≤ M*(2*X) := Nat.mul_le_mul_left M hh
    _ = 2*(M*X) := by ring

theorem progression_sieve (M b : ℕ) (hb : b < M) :
    ∀ᶠ X : ℕ in atTop, progressionMean M b smoothTerm X - progressionMean M b lowerLoss X -
      progressionMean M b upperLoss X - progressionMean M b excessTerm X ≤
        3 * ((countBelow (progressionSet M b) (2*X) - countBelow (progressionSet M b) X)/X) := by
  filter_upwards [eventually_ge_atTop (2^18 : ℕ)] with X hX
  have hphys : 2^18 ≤ M*X := hX.trans (Nat.le_mul_of_pos_left X (by omega))
  have hs := sum_le_sum fun t ht => pointwise_sieve hphys (in_physical_dyad M b X t hb ht)
  simp only [sum_sub_distrib, ← mul_sum] at hs
  let f := fun t => if t ∈ progressionSet M b then (1 : ℝ) else 0
  have hc := sum_range_add_sum_Ico f (show X ≤ 2*X by omega)
  simp only [f, indicator_count] at hc
  change _ ≤ 3 * ∑ t ∈ Ico X (2*X), if t ∈ progressionSet M b then (1 : ℝ) else 0 at hs
  simp only [progressionMean, ← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  linarith

/-- The same quantitative lower density in the progression parameter for every
fixed normalized residue, from the four explicit restricted moments. -/
theorem progression_density_of_moments (M b : ℕ) (hb : b < M) {ρ : ℝ → ℝ} {μ θ : ℝ}
    (analytics : SharpAnalytic ρ μ θ)
    (moments : MomentBounds ρ μ θ (progressionMean M b smoothTerm) (progressionMean M b lowerLoss)
      (progressionMean M b upperLoss) (progressionMean M b excessTerm)) :
    (densityFloor : ℝ) ≤ (progressionSet M b).lowerDensity := by
  apply lowerDensity_of_dyads
  filter_upwards [eventual_dyadic_bound analytics moments (progression_sieve M b hb),
    eventually_ge_atTop (1 : ℕ)] with X hx hX
  have hpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have := (le_div_iff₀ hpos).mp hx.le
  linarith

end CurioSAI.AdjacentDensity

#print axioms CurioSAI.AdjacentDensity.progression_sieve
#print axioms CurioSAI.AdjacentDensity.progression_density_of_moments
