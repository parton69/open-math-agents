import DyadicPairPolynomialBridge
import ThinShiftDensity
import Mathlib.Data.Int.Interval

/-!
# Exact interface for the classical polynomial S-part finiteness input

This file does not prove or axiomatize a Diophantine finiteness theorem.
`CubicValueFiniteness` is an explicit theorem parameter. The accompanying
paper proof derives it from Bugeaud--Evertse--Gyory, Theorem 2.2. The Lean
theorems here verify all remaining finite-union and density steps for the
actual high-excess weird-number predicate.
-/

namespace WeirdAbundance.DensityOneReduction

open NearCubeSuccessor DyadicPairPolynomialBridge ThinShiftDensity

/-- Exponents represented by one of the bounded integer cubics. -/
def CubicExponentSet (A b c : ℤ) : Set ℕ :=
  {k : ℕ | ∃ t : ℤ, 2 ≤ t ∧
    A^2*b*(2 : ℤ)^(k+1) = A^2*b*t^3 + A*(c+b^2)*t^2 +
      (b*c+A^3-1)*t + A^2*b}

/-- The precise external mathematical input, supplied as a parameter below.
No instance of this proposition is declared or assumed globally. -/
def CubicValueFiniteness : Prop :=
  ∀ A b c : ℤ, 2 ≤ A → 0 < b → b < A →
    -A^2-b^2 < c → c < 2*A*b → c+b^2 < 3*A*b →
    (CubicExponentSet A b c).Finite

theorem finite_bad_pairs_of_cubic_finiteness
    (finiteCubic : CubicValueFiniteness) (r : ℕ) (hr : 1 ≤ r) :
    Set.Finite {k : ℕ | ¬ UnitCubicExponent k ∧
      ¬ UnitCubicExponent (k+3*r)} := by
  let A : ℤ := (2 : ℤ)^r
  have hA : 2 ≤ A := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hr
    simpa [A] using hp
  let B : Set ℤ := {b | 0 < b ∧ b < A}
  let C (b : ℤ) : Set ℤ :=
    {c | -A^2-b^2 < c ∧ c < 2*A*b ∧ c+b^2 < 3*A*b}
  have hB : B.Finite := (Set.finite_Icc (1 : ℤ) (A-1)).subset (by
    intro b hb
    dsimp [B] at hb
    exact ⟨by omega, by omega⟩)
  have hC (b : ℤ) : (C b).Finite :=
    (Set.finite_Icc (-A^2-b^2+1) (2*A*b-1)).subset (by
      intro c hc
      dsimp [C] at hc
      exact ⟨by omega, by omega⟩)
  have hunion : (⋃ b ∈ B, ⋃ c ∈ C b, CubicExponentSet A b c).Finite :=
    hB.biUnion fun b hb => (hC b).biUnion fun c hc =>
      finiteCubic A b c hA hb.1 hb.2 hc.1 hc.2.1 hc.2.2
  apply hunion.subset
  intro k hk
  obtain ⟨t, b, c, ht, hb, hbA, hc0, hc1, hc2, heq⟩ :=
    bad_pair_bounded_polynomial k r hr hk.1 hk.2
  simp only [Set.mem_iUnion]
  exact ⟨b, ⟨hb, hbA⟩, c, ⟨hc0, hc1, hc2⟩, t, ht, heq⟩

/-- Conditional only on the explicitly stated classical finiteness input. -/
theorem unit_density_one_of_cubic_finiteness
    (finiteCubic : CubicValueFiniteness) :
    CountDensityOne UnitCubicExponent :=
  finite_bad_pairs_imply_density_one UnitCubicExponent
    (finite_bad_pairs_of_cubic_finiteness finiteCubic)

#print axioms finite_bad_pairs_of_cubic_finiteness
#print axioms unit_density_one_of_cubic_finiteness

end WeirdAbundance.DensityOneReduction
