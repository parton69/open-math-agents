import IntegerCubicRoots
import UniformDensityOne
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reduction to a standard polynomial pure-power-value finiteness theorem

The root condition of the integer cubic family is proved here. The remaining
external input is a general pure-power-value finiteness theorem for nonzero
integer polynomials with two distinct complex roots, a standard consequence
of the published polynomial S-part estimate. It is an explicit parameter,
not an axiom declaration, and is not proved in this development.
-/

namespace WeirdAbundance.CubicPowerFinitenessBridge

open Polynomial IntegerCubicRoots DensityOneReduction UniformDensityOne NearCubeSuccessor

/-- A standard Diophantine finiteness input, never a global assumption.
It follows from BEG Theorem 2.2 by taking the prime support of m*g. -/
def PolynomialPowerValueFiniteness : Prop :=
  ∀ f : ℤ[X], f ≠ 0 →
    (∃ x y : ℂ, x ≠ y ∧ IsRoot (f.map (Int.castRingHom ℂ)) x ∧
      IsRoot (f.map (Int.castRingHom ℂ)) y) →
    ∀ m g : ℤ, 0 < m → 2 ≤ g →
      Set.Finite {k : ℕ | ∃ t : ℤ, f.eval t = m*g^k}

theorem cubic_finiteness_of_polynomial_power_finiteness
    (finitePower : PolynomialPowerValueFiniteness) : CubicValueFiniteness := by
  intro A b c hA hb _ _ _ hc
  have hApos : 0 < A := by omega
  have hm : 0 < 2*A^2*b := by positivity
  have hfinite := finitePower (integerCubic A b c)
    (integer_cubic_ne_zero A b c hA hb)
    (integer_cubic_two_distinct_roots ℂ A b c hA hb hc)
    (2*A^2*b) 2 hm (by norm_num)
  apply hfinite.subset
  intro k hk
  obtain ⟨t, _, heq⟩ := hk
  refine ⟨t, ?_⟩
  rw [eval_integer_cubic]
  calc
    A^2*b*t^3 + A*(c+b^2)*t^2 + (b*c+A^3-1)*t + A^2*b =
        A^2*b*(2 : ℤ)^(k+1) := heq.symm
    _ = (2*A^2*b)*(2 : ℤ)^k := by rw [pow_succ]; ring

/-- Uniform density one reduced to the standard general finiteness theorem. -/
theorem unit_uniform_density_one_of_polynomial_power_finiteness
    (finitePower : PolynomialPowerValueFiniteness) :
    UniformCountDensityOne UnitCubicExponent :=
  unit_uniform_density_one_of_cubic_finiteness
    (cubic_finiteness_of_polynomial_power_finiteness finitePower)

#print axioms cubic_finiteness_of_polynomial_power_finiteness
#print axioms unit_uniform_density_one_of_polynomial_power_finiteness

end WeirdAbundance.CubicPowerFinitenessBridge
