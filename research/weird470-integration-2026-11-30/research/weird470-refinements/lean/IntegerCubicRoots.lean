import CubicDistinctRoots

/-!
# Integer cubic root condition

The bounded integer cubic is nonzero and has two distinct roots over every
algebraically closed characteristic-zero field. This module contains only
elementary algebra and no external Diophantine finiteness assumption.
-/

namespace WeirdAbundance.IntegerCubicRoots

open Polynomial CubicDistinctRoots

noncomputable def integerCubic (A b c : ℤ) : ℤ[X] :=
  C (A^2*b)*X^3 + C (A*(c+b^2))*X^2 + C (b*c+A^3-1)*X + C (A^2*b)

lemma eval_integer_cubic (A b c t : ℤ) :
    (integerCubic A b c).eval t =
      A^2*b*t^3 + A*(c+b^2)*t^2 + (b*c+A^3-1)*t + A^2*b := by
  simp [integerCubic]

theorem integer_cubic_ne_zero (A b c : ℤ) (hA : 2 ≤ A) (hb : 0 < b) :
    integerCubic A b c ≠ 0 := by
  intro hz
  have hc := congrArg (fun f : ℤ[X] => f.coeff 3) hz
  simp only [integerCubic, coeff_add, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C, coeff_zero] at hc
  norm_num at hc
  rcases hc with ha0 | hb0 <;> omega

theorem integer_cubic_two_distinct_roots
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (A b c : ℤ) (hA : 2 ≤ A) (hb : 0 < b) (hc : c+b^2 < 3*A*b) :
    ∃ x y : K, x ≠ y ∧
      IsRoot ((integerCubic A b c).map (Int.castRingHom K)) x ∧
      IsRoot ((integerCubic A b c).map (Int.castRingHom K)) y := by
  let a : ℚ := ((c+b^2 : ℤ) : ℚ) / ((A*b : ℤ) : ℚ)
  let d : ℚ := ((b*c+A^3-1 : ℤ) : ℚ) / ((A^2*b : ℤ) : ℚ)
  have hApos : 0 < A := by omega
  have hAbpos : (0 : ℚ) < ((A*b : ℤ) : ℚ) := by
    exact_mod_cast mul_pos hApos hb
  have ha : a < 3 := by
    dsimp [a]
    apply (div_lt_iff₀ hAbpos).mpr
    exact_mod_cast (show c+b^2 < 3*(A*b) by simpa only [mul_assoc] using hc)
  have hAK : (A : K) ≠ 0 := by exact_mod_cast (ne_of_gt hApos)
  have hbK : (b : K) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  have scaled_eval (z : K) :
      ((integerCubic A b c).map (Int.castRingHom K)).eval z =
        ((A^2*b : ℤ) : K) * (normalizedCubic K a d).eval z := by
    simp only [integerCubic, normalizedCubic, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, eval_add,
      eval_mul, eval_pow, eval_C, eval_X, eval_one]
    dsimp [a, d]
    push_cast
    field_simp [hAK, hbK]
    <;> ring
  have transfer (z : K) (hz : IsRoot (normalizedCubic K a d) z) :
      IsRoot ((integerCubic A b c).map (Int.castRingHom K)) z := by
    change ((integerCubic A b c).map (Int.castRingHom K)).eval z = 0
    rw [scaled_eval, hz, mul_zero]
  obtain ⟨x, y, hxy, hx, hy⟩ := normalized_cubic_two_distinct_roots K a d ha
  exact ⟨x, y, hxy, transfer x hx, transfer y hy⟩

#print axioms integer_cubic_ne_zero
#print axioms integer_cubic_two_distinct_roots

end WeirdAbundance.IntegerCubicRoots
