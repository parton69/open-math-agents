import SharpArithmetic

namespace OMA.SharpAdjacent

open Filter Set
open scoped Topology

/-- Limits of the four normalized summands of the two-tag sieve. -/
structure MomentBounds (ρ : ℝ → ℝ) (μ θ : ℝ)
    (smooth other anchor excess : ℕ → ℝ) where
  (smoothLimit otherLimit anchorLimit excessLimit : ℝ)
  (smooth_converges : Tendsto smooth atTop (𝓝 smoothLimit))
  (other_converges : Tendsto other atTop (𝓝 otherLimit))
  (anchor_converges : Tendsto anchor atTop (𝓝 anchorLimit))
  (excess_converges : Tendsto excess atTop (𝓝 excessLimit))
  (smooth_lower : ρ 11 * (Real.log (40/39))^2/2 * ρ (201/80) ≤ smoothLimit)
  (other_upper : otherLimit ≤ ρ 11 * (Real.log (40/39))^2/2 * (μ + (diagonal : ℝ)))
  (anchor_upper : anchorLimit ≤ (Real.log (40/39))^2/2 * θ)
  (excess_upper : excessLimit ≤ ρ 11 * (Real.log (40/39))^4/8)

/-- The limiting moments give an eventual strict bound on the good dyadic fraction. -/
theorem eventual_dyadic_bound {ρ : ℝ → ℝ} {μ θ : ℝ}
    (analytics : SharpAnalytic ρ μ θ)
    {smooth other anchor excess good : ℕ → ℝ}
    (moments : MomentBounds ρ μ θ smooth other anchor excess)
    (sieve : ∀ᶠ X in atTop, smooth X - other X - anchor X - excess X ≤ 3 * good X) :
    ∀ᶠ X in atTop, (densityFloor : ℝ) < good X := by
  have h := sharp_deduction analytics
  have upper :
      3 * sieveValue ρ μ θ ≤
        moments.smoothLimit - moments.otherLimit - moments.anchorLimit - moments.excessLimit := by
    linarith [moments.smooth_lower, moments.other_upper, moments.anchor_upper,
      moments.excess_upper, show
      3 * sieveValue ρ μ θ =
        ρ 11 * (Real.log (40/39))^2/2 * ρ (201/80) -
        ρ 11 * (Real.log (40/39))^2/2 * (μ + (diagonal : ℝ)) -
        (Real.log (40/39))^2/2 * θ - ρ 11 * (Real.log (40/39))^4/8 by
          unfold sieveValue
          ring]
  have hlim := ((moments.smooth_converges.sub moments.other_converges).sub
    moments.anchor_converges).sub moments.excess_converges
  have ht : 3*(densityFloor : ℝ) <
      moments.smoothLimit - moments.otherLimit - moments.anchorLimit - moments.excessLimit := by
    linarith
  filter_upwards [hlim.eventually (Ioi_mem_nhds ht), sieve] with X hx hx'
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hx hx') (by norm_num)

/-- A dyadic count bound loses only a constant when the target slope is reduced. -/
theorem ordinary_affine_bound (F : ℕ → ℝ) (mono : Monotone F)
    (nonnegative : ∀ X, 0 ≤ F X) {c d : ℝ} (hd : 0 ≤ d) (hdc : d < c)
    (dyadic : ∀ᶠ X : ℕ in atTop, c*(X : ℝ) ≤ F (2*X) - F X) :
    ∃ B : ℕ, ∀ N : ℕ, d*(N : ℝ) - d*(2*(B : ℝ)) ≤ F N := by
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 dyadic
  obtain ⟨B₁, hB₁⟩ := exists_nat_ge (d/(c-d))
  let B := max 1 (max B₀ B₁)
  have Bpos : 0 < B := by dsimp [B]; omega
  have B₀B : B₀ ≤ B := by dsimp [B]; omega
  have B₁B : B₁ ≤ B := by dsimp [B]; omega
  refine ⟨B, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < 2*B
    · have hn : (N : ℝ) ≤ 2*(B : ℝ) := by
        exact_mod_cast (show N ≤ 2*B by omega)
      linarith [mul_le_mul_of_nonneg_left hn hd, nonnegative N]
    · let X := N / 2
      have xB : B ≤ X := by dsimp [X]; omega
      have xlt : X < N := by dsimp [X]; omega
      have hlo : 2*X ≤ N := by dsimp [X]; omega
      have hhi : (N : ℝ) ≤ 2*(X : ℝ)+1 := by
        exact_mod_cast (show N ≤ 2*X+1 by dsimp [X]; omega)
      have hlarge : d ≤ (c-d)*(X : ℝ) := by
        have bx : (B₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast B₁B.trans xB
        have hh := (div_le_iff₀ (sub_pos.mpr hdc)).1 (hB₁.trans bx)
        linarith
      have drop := hB₀ X (B₀B.trans xB)
      have prev := ih X xlt
      have inc := mono hlo
      linarith [mul_le_mul_of_nonneg_left hhi hd]

/-- If the dyadic good fraction is expressed as a normalized difference
of a nondecreasing count, the ordinary lower density exceeds 2^-63. -/
theorem eventual_ordinary_bound {ρ : ℝ → ℝ} {μ θ : ℝ}
    (analytics : SharpAnalytic ρ μ θ)
    {smooth other anchor excess : ℕ → ℝ}
    (moments : MomentBounds ρ μ θ smooth other anchor excess)
    (F : ℕ → ℝ) (mono : Monotone F) (nonnegative : ∀ X, 0 ≤ F X)
    (sieve : ∀ᶠ X in atTop, smooth X - other X - anchor X - excess X ≤
      3 * ((F (2*X) - F X) / X)) :
    ∃ e : ℝ, (1 : ℝ)/2^63 < e ∧ ∀ᶠ N in atTop, e ≤ F N / N := by
  have hc : (1 : ℝ)/2^63 < (densityFloor : ℝ) := by
    norm_num [densityFloor]
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hc
  obtain ⟨e, he₁, he₂⟩ := exists_between hd₁
  have hd₀ : 0 ≤ d := by linarith [show (0 : ℝ) < 1 / 2^63 by positivity]
  have hdyad : ∀ᶠ X : ℕ in atTop, (densityFloor : ℝ)*X ≤ F (2*X) - F X := by
    filter_upwards [eventual_dyadic_bound analytics moments sieve,
      eventually_ge_atTop (1 : ℕ)] with X hx hX
    have xp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    exact (le_div_iff₀ xp).1 hx.le
  obtain ⟨B, hB⟩ := ordinary_affine_bound F mono nonnegative hd₀ hd₂ hdyad
  obtain ⟨C, hC⟩ := exists_nat_ge (d*(2*(B : ℝ))/(d-e))
  refine ⟨e, he₁, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (1 : ℕ)] with N hN hN'
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcN : (C : ℝ) ≤ N := by exact_mod_cast hN
  have hbig := (div_le_iff₀ (sub_pos.mpr he₂)).1 (hC.trans hcN)
  exact (le_div_iff₀ np).2 (by linarith [hB N])

end OMA.SharpAdjacent

#print axioms OMA.SharpAdjacent.eventual_ordinary_bound
