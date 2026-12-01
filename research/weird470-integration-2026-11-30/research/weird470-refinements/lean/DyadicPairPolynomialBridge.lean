import DyadicPairPolynomial
import NearCubeSpacing

/-!
# Bridge from actual weird-number exponents to the bounded polynomial reduction

This verifies that the independently checked arithmetic predicate is exactly
the previously certified near-cube obstruction, and transfers the reduction
to pairs of failures of the high-excess unit cubic bound. No S-unit or
Diophantine approximation theorem is assumed here.
-/

namespace WeirdAbundance.DyadicPairPolynomialBridge

open NearCubeSuccessor DyadicPairPolynomial

theorem obstruction_iff (M : ℤ) : CoreObstruction M ↔ NearCubeCore M := Iff.rfl

/-- Every fixed-spacing pair of failures comes from finitely many bounded
cubic coefficient pairs. This is the completed elementary formalization. -/
theorem bad_pair_bounded_polynomial (k r : ℕ) (hr : 1 ≤ r)
    (hbad : ¬ UnitCubicExponent k) (hbad' : ¬ UnitCubicExponent (k+3*r)) :
    ∃ t b c : ℤ, 2 ≤ t ∧ 0 < b ∧ b < (2 : ℤ)^r ∧
      -((2 : ℤ)^r)^2-b^2 < c ∧ c < 2*(2 : ℤ)^r*b ∧
      c+b^2 < 3*(2 : ℤ)^r*b ∧
      ((2 : ℤ)^r)^2*b*(2 : ℤ)^(k+1) = ((2 : ℤ)^r)^2*b*t^3 +
        (2 : ℤ)^r*(c+b^2)*t^2 + (b*c+((2 : ℤ)^r)^3-1)*t +
          ((2 : ℤ)^r)^2*b := by
  have hM : NearCubeCore ((2 : ℤ)^(k+1)-1) := by
    by_contra hn
    exact hbad (unit_of_no_near_cube k hn)
  have hN : NearCubeCore ((2 : ℤ)^(k+3*r+1)-1) := by
    by_contra hn
    exact hbad' (unit_of_no_near_cube (k+3*r) hn)
  have hA : (2 : ℤ) ≤ (2 : ℤ)^r := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hr
    simpa using hp
  have heq : (2 : ℤ)^(k+3*r+1)-1 =
      ((2 : ℤ)^r)^3*((2 : ℤ)^(k+1)-1+1)-1 := by
    rw [show k+3*r+1 = (k+1)+r*3 by omega, pow_add, pow_mul]
    ring
  have h := paired_cores_bounded_polynomial hA
    ((obstruction_iff _).mpr hM) ((obstruction_iff _).mpr hN) heq
  simpa only [sub_add_cancel] using h

#print axioms obstruction_iff
#print axioms bad_pair_bounded_polynomial

end WeirdAbundance.DyadicPairPolynomialBridge
