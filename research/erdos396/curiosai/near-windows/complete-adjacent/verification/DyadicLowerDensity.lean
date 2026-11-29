import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! A lower estimate valid on every sufficiently large dyad gives the same
lower natural density over all initial segments. -/
namespace CurioSAI.AdjacentDensity

open Filter Set

noncomputable def countBelow (s : Set ℕ) (n : ℕ) : ℝ := (s ∩ Iio n).ncard

private theorem countBelow_mono (s : Set ℕ) : Monotone (countBelow s) := by
  intro m n h
  unfold countBelow
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right s (Set.Iio_subset_Iio h))
    ((Set.finite_Iio n).subset Set.inter_subset_right)

private theorem countBelow_nonneg (s : Set ℕ) (n : ℕ) : 0 ≤ countBelow s n :=
  Nat.cast_nonneg _

private theorem partialDensity_eq (s : Set ℕ) (n : ℕ) :
    s.partialDensity Set.univ n = countBelow s n / n := by
  simp [Set.partialDensity, countBelow]

/-- A linear lower estimate for the dyadic increments can lose an arbitrarily
small slope when transferred to every initial segment, with a fixed additive error. -/
private theorem linear_lower {s : Set ℕ} {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    (h : ∀ᶠ x : ℕ in atTop, countBelow s x + d * x ≤ countBelow s (2 * x)) :
    ∃ B : ℝ, ∀ n : ℕ, c * n ≤ countBelow s n + B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨K, hK⟩ := exists_nat_gt (c / (d-c))
  have hgap : c ≤ (d - c) * (K : ℝ) := by
    have := (div_lt_iff₀ (sub_pos.mpr hcd)).mp hK
    linarith
  let T := max N K + 1
  refine ⟨c * (2 * T : ℕ), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2 * T
    · have hcn := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ (2 * T : ℕ) by exact_mod_cast hsmall) hc
      linarith [countBelow_nonneg s n]
    · let x := n / 2
      have hT : T ≤ x := by dsimp [x]; omega
      have hxN : N ≤ x := le_trans (by dsimp [T]; omega) hT
      have hxK : K ≤ x := le_trans (by dsimp [T]; omega) hT
      have hxn : x < n := by dsimp [x]; omega
      have heven : 2 * x ≤ n := by dsimp [x]; omega
      have hup : n ≤ 2 * x + 1 := by dsimp [x]; omega
      have hslack : c ≤ (d-c) * (x : ℝ) := hgap.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hxK) (sub_nonneg.mpr hcd.le))
      have hn' : (n : ℝ) ≤ 2 * (x : ℝ) + 1 := by exact_mod_cast hup
      have hcstep := mul_le_mul_of_nonneg_left hn' hc
      linarith [ih x hxn, hN x hxN, countBelow_mono s heven]

theorem lowerDensity_of_dyads {s : Set ℕ} {d : ℝ}
    (h : ∀ᶠ x : ℕ in atTop, countBelow s x + d * x ≤ countBelow s (2 * x)) :
    d ≤ s.lowerDensity := by
  by_contra! hbad
  obtain ⟨b, hb, hbd⟩ := exists_between hbad
  obtain ⟨c, hbc, hcd⟩ := exists_between hbd
  have hb0 := (Set.lowerDensity_nonneg s).trans hb.le
  obtain ⟨B, hB⟩ := linear_lower (hb0.trans hbc.le) hcd h
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (c - b))
  have hBN : B ≤ (c-b) * (N : ℝ) := by
    have := (div_lt_iff₀ (sub_pos.mpr hbc)).mp hN
    linarith
  have hlim : b ≤ s.lowerDensity := by
    unfold Set.lowerDensity
    apply le_liminf_of_le
    · have hupper : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·)
          (fun n => s.partialDensity Set.univ n) :=
        isBoundedUnder_of_eventually_le (.of_forall (fun (n : ℕ) => s.partialDensity_le_one Set.univ n))
      exact hupper.isCoboundedUnder_ge
    · filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      rw [partialDensity_eq, le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))]
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
      have := hBN.trans (mul_le_mul_of_nonneg_left hNn (sub_nonneg.mpr hbc.le))
      linarith [hB n]
  exact (not_le_of_gt hb) hlim

def adjacentSet : Set ℕ := {n | 2 ≤ n ∧ n * (n - 1) ∣ n.centralBinom}

/-- The precise lower natural density statement follows once the analytic
dyadic estimate holds with any constant strictly above the displayed bound. -/
theorem adjacent_density_of_dyads {d : ℝ} (hgap : (1 : ℝ) / 2^63 < d)
    (h : ∀ᶠ x : ℕ in atTop,
      countBelow adjacentSet x + d * x ≤ countBelow adjacentSet (2 * x)) :
    (1 : ℝ) / 2^63 < adjacentSet.lowerDensity :=
  hgap.trans_le (lowerDensity_of_dyads h)

end CurioSAI.AdjacentDensity

#print axioms CurioSAI.AdjacentDensity.lowerDensity_of_dyads
#print axioms CurioSAI.AdjacentDensity.adjacent_density_of_dyads
