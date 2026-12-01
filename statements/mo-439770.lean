import Mathlib

open MeasureTheory Set
open scoped BigOperators

/-!
MathOverflow 439770 asks for a derivation of the tabulated complete elliptic Mellin transform.
For positive real parameters the proof derives the quadratic Gauss series for the Legendre
function and certifies the geometric error of its finite truncations.
See https://mathoverflow.net/questions/439770/.
-/

namespace OMA.S_mo_439770

noncomputable def gaussTerm (α w : ℝ) (n : ℕ) : ℝ :=
  Ring.multichoose (α/2) n * Ring.multichoose ((1-α)/2) n * w^n

noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi/2), 1 / Real.sqrt (1-k^2 * Real.sin θ ^ 2)

noncomputable def ellipticMellinIntegrand (a z α x : ℝ) : ℝ :=
  x^(α-1)/Real.sqrt ((a+x)^2+z^2) *
    ellipticK (2*Real.sqrt (a*x)/Real.sqrt ((a+x)^2+z^2))

noncomputable def legendre (α y : ℝ) : ℝ :=
  ∑' n : ℕ, Ring.multichoose (α/2) n * Ring.multichoose ((1-α)/2) n * (1-y^2)^n

noncomputable def legendreTruncation (α y : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, gaussTerm α (1-y^2) n

/-- The absolutely convergent elliptic Mellin transform and a uniform certificate for
truncating the normalized Legendre series at any positive real argument at most one. -/
theorem main :
    ∀ a z α : ℝ, 0 < a → 0 < z → 0 < α → α < 1 →
      (IntegrableOn (ellipticMellinIntegrand a z α) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), ellipticMellinIntegrand a z α x) =
          (Real.sqrt Real.pi/4) * Real.Gamma (α/2) * Real.Gamma ((1-α)/2) *
            (a^2+z^2)^((α-1)/2) * legendre α (z/Real.sqrt (a^2+z^2))) ∧
      (∀ y : ℝ, 0 < y → y ≤ 1 → ∀ N : ℕ,
        0 ≤ legendre α y - legendreTruncation α y N ∧
          legendre α y - legendreTruncation α y N ≤ (1-y^2)^N / y^2) := by
  sorry

end OMA.S_mo_439770
