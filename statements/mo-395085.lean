import Mathlib

/-!
# The zero base point in the proposed Magnus expansion

Source: https://mathoverflow.net/questions/395085/infinite-sum-of-iterated-integrals-of-matrix-products
Credit: @parton69

The degree-one term in the question has one permutation and a nonzero
scalar coefficient. Its upper right coordinate, on the positive real
path, is the integral of `1/t` from zero to `z`. With a positive cutoff
`a` the whole degree-one matrix has the two off-diagonal entries shown
below. The upper right entry diverges logarithmically as `a → 0+`, so
the given series of ordinary improper iterated integrals is undefined.
A positive base point or an explicit regularization changes this endpoint
condition.
-/

namespace OMA.S_mo_395085

open Filter MeasureTheory Topology
open scoped Interval

noncomputable def kernel (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1/t; 1/(2*(t-1)^2), 0]

theorem main : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    (∀ a ∈ Set.Ioc (0 : ℝ) z,
      (∫ t in a..z, kernel t 0 1) = Real.log (z/a) ∧
      (∫ t in a..z, kernel t 1 0) = 1/(2*(1-z)) - 1/(2*(1-a))) ∧
    Tendsto (fun a => ∫ t in a..z, kernel t 0 1) (𝓝[>] 0) atTop ∧
    ¬ IntervalIntegrable (fun t => kernel t 0 1) volume 0 z := by
  sorry

end OMA.S_mo_395085
