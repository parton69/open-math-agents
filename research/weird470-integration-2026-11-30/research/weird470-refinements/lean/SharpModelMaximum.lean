import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Exact maximum within the arithmetic sharpness family

This module concerns only the explicit family
`M = t^3+t^2+t`, `E = t^5+2*t^4+t^3+t^2-1`, for integer `t >= 2`.
It does not reduce all block-free arithmetic tuples to this family, and it
does not assume or establish primality or a dyadic value of `M+1`.

The maximum of `E^3/M^5` in this family occurs uniquely at `t=9`.
The proof is an exact polynomial identity with positive coefficients after
the translation `t = 9+u`, followed by seven finite integer cases.
-/

namespace WeirdAbundance.SharpModelMaximum

def mass (t : ℤ) : ℤ := t ^ 3 + t ^ 2 + t

def excess (t : ℤ) : ℤ := t ^ 5 + 2 * t ^ 4 + t ^ 3 + t ^ 2 - 1

def numerator : ℤ := 388697347592000

def denominator : ℤ := 368484741360099

private def shiftedPolynomial (u : ℤ) : ℤ :=
    20212606231901 * u ^ 14
  + 2461280131106041 * u ^ 13
  + 138516269610521676 * u ^ 12
  + 4771913893515287799 * u ^ 11
  + 112324550412333806982 * u ^ 10
  + 1908877777241390541075 * u ^ 9
  + 24117129813742835932737 * u ^ 8
  + 229669030771837530438138 * u ^ 7
  + 1652156296503425064481998 * u ^ 6
  + 8899875093378508441765024 * u ^ 5
  + 35136532213550783367034076 * u ^ 4
  + 97683281756454063676897800 * u ^ 3
  + 177902426214904397591376792 * u ^ 2
  + 184008801376938821961983760 * u
  + 75277738672593293958357600

private theorem shiftedPolynomial_pos (u : ℤ) (hu : 0 ≤ u) :
    0 < shiftedPolynomial u := by
  dsimp [shiftedPolynomial]
  positivity

private theorem gap_identity (t : ℤ) :
    numerator * mass t ^ 5 - denominator * excess t ^ 3 =
      (t - 9) * shiftedPolynomial (t - 9) := by
  dsimp [numerator, denominator, mass, excess, shiftedPolynomial]
  ring

/-- The exact rational upper bound within the explicit sharpness family. -/
theorem maximum_certificate (t : ℤ) (ht : 2 ≤ t) :
    368484741360099 * excess t ^ 3 ≤
      388697347592000 * mass t ^ 5 := by
  by_cases h9 : 9 ≤ t
  · have hu : 0 ≤ t - 9 := by omega
    have hpos := (shiftedPolynomial_pos (t - 9) hu).le
    have hgap : 0 ≤ numerator * mass t ^ 5 - denominator * excess t ^ 3 := by
      rw [gap_identity]
      exact mul_nonneg hu hpos
    dsimp [numerator, denominator] at hgap
    omega
  · have ht8 : t ≤ 8 := by omega
    interval_cases t <;> norm_num [mass, excess]

/-- Every other integer parameter gives a strictly smaller ratio. -/
theorem strict_unless_nine (t : ℤ) (ht : 2 ≤ t) (hne : t ≠ 9) :
    368484741360099 * excess t ^ 3 <
      388697347592000 * mass t ^ 5 := by
  by_cases h9 : 9 ≤ t
  · have hu : 0 < t - 9 := by omega
    have hgap : 0 < numerator * mass t ^ 5 - denominator * excess t ^ 3 := by
      rw [gap_identity]
      exact mul_pos hu (shiftedPolynomial_pos (t - 9) hu.le)
    dsimp [numerator, denominator] at hgap
    omega
  · have ht8 : t ≤ 8 := by omega
    interval_cases t <;> norm_num [mass, excess]

/-- Equality characterizes the unique maximizing integer parameter. -/
theorem equality_iff_nine (t : ℤ) (ht : 2 ≤ t) :
    368484741360099 * excess t ^ 3 =
      388697347592000 * mass t ^ 5 ↔ t = 9 := by
  constructor
  · intro heq
    by_contra hne
    have hstrict := strict_unless_nine t ht hne
    exact (ne_of_lt hstrict) heq
  · rintro rfl
    norm_num [mass, excess]

/-- The numerator and denominator come directly from the maximizing tuple. -/
theorem values_at_nine :
    mass 9 = 819 ∧ excess 9 = 72980 ∧
    excess 9 ^ 3 = 388697347592000 ∧ mass 9 ^ 5 = 368484741360099 := by
  norm_num [mass, excess]

end WeirdAbundance.SharpModelMaximum
