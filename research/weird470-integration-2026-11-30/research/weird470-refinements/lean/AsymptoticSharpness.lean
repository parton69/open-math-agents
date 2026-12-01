import AsymptoticCubic

/-!
# Sharpness of the polynomial cubic remainder

The arithmetic block-free family already proved in `GeneralAbundance` has
`M=t^3+t^2+t`, `E=t^5+2t^4+t^3+t^2-1`. Along this family
`(E^3-M^5)^3/M^14` approaches one. We prove the rational sharpness statement
using explicit integer estimates rather than limits or nonintegral powers.

The core is not assumed dyadic and the factors are not assumed prime.
Consequently this is optimality in the unrestricted divisor-block arithmetic
model, not optimality among actual weird numbers or dyadic cores.
-/

namespace WeirdAbundance.AsymptoticSharpness

set_option maxHeartbeats 2000000

def core (t : ℤ) : ℤ := t ^ 3 + t ^ 2 + t
def excess (t : ℤ) : ℤ := t ^ 5 + 2 * t ^ 4 + t ^ 3 + t ^ 2 - 1
def defect (t : ℤ) : ℤ := excess t ^ 3 - core t ^ 5

lemma defect_lower (t : ℤ) (ht : 1 ≤ t) :
    t ^ 14 - 189 * t ^ 12 ≤ defect t := by
  have hu : 0 ≤ t - 1 := by omega
  have hp : 0 ≤ 182 * (t - 1) ^ 12 + 2166 * (t - 1) ^ 11 +
      11784 * (t - 1) ^ 10 + 38709 * (t - 1) ^ 9 +
      85362 * (t - 1) ^ 8 + 132786 * (t - 1) ^ 7 +
      148787 * (t - 1) ^ 6 + 120170 * (t - 1) ^ 5 +
      68602 * (t - 1) ^ 4 + 26387 * (t - 1) ^ 3 +
      6179 * (t - 1) ^ 2 + 688 * (t - 1) + 9 := by positivity
  dsimp [defect, excess, core]
  nlinarith only [hp]

lemma core_fourteenth_upper (t : ℤ) (ht : 2 ≤ t) :
    core t ^ 14 ≤ t ^ 42 + 32766 * t ^ 41 := by
  have ht0 : 0 ≤ t := by omega
  have ht2 : 0 ≤ t - 2 := by omega
  have hcore0 : 0 ≤ core t := by dsimp [core]; positivity
  have hcore : core t ≤ t ^ 2 * (t + 2) := by
    dsimp [core]
    nlinarith only [mul_nonneg ht0 (show 0 ≤ t - 1 by omega)]
  have hp : 0 ≤ 2 * (t - 2) *
      (16369 * t ^ 12 + 32556 * t ^ 11 + 63656 * t ^ 10 +
       119304 * t ^ 9 + 206576 * t ^ 8 + 317056 * t ^ 7 +
       414464 * t ^ 6 + 444544 * t ^ 5 + 376576 * t ^ 4 +
       240640 * t ^ 3 + 108544 * t ^ 2 + 30720 * t + 4096) := by positivity
  have hpoly : (t + 2) ^ 14 ≤ t ^ 14 + 32766 * t ^ 13 := by nlinarith only [hp]
  calc
    core t ^ 14 ≤ (t ^ 2 * (t + 2)) ^ 14 := pow_le_pow_left₀ hcore0 hcore 14
    _ = t ^ 28 * (t + 2) ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 28 * (t ^ 14 + 32766 * t ^ 13) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = t ^ 42 + 32766 * t ^ 41 := by ring

lemma defect_cube_lower (t : ℤ) (ht : 14 ≤ t) :
    t ^ 42 - 567 * t ^ 40 < defect t ^ 3 := by
  have ht0 : 0 < t := by omega
  have hsquare : 189 ≤ t ^ 2 := by nlinarith only [sq_nonneg (t - 14), ht]
  have hL : 0 ≤ t ^ 14 - 189 * t ^ 12 := by
    have hp := mul_nonneg (show 0 ≤ t ^ 12 by positivity)
      (sub_nonneg.mpr hsquare)
    nlinarith only [hp]
  have hpow := pow_le_pow_left₀ hL (defect_lower t (by omega)) 3
  have hpos : 0 < 107163 * t ^ 36 * (t ^ 2 - 63) := by
    have h : 0 < t ^ 2 - 63 := by omega
    positivity
  have heq : (t ^ 14 - 189 * t ^ 12) ^ 3 =
      t ^ 42 - 567 * t ^ 40 + 107163 * t ^ 36 * (t ^ 2 - 63) := by ring
  have hlt : t ^ 42 - 567 * t ^ 40 < (t ^ 14 - 189 * t ^ 12) ^ 3 := by
    rw [heq]
    linarith only [hpos]
  exact hlt.trans_le hpow

lemma rational_remainder_margin (t b : ℤ) (ht : 14 ≤ t) (hb : 1 ≤ b)
    (hscale : 33333 * b < t) :
    (b - 1) * core t ^ 14 < b * defect t ^ 3 := by
  have ht0 : 0 < t := by omega
  have hb0 : 0 < b := by omega
  have hleft := mul_le_mul_of_nonneg_left (core_fourteenth_upper t (by omega))
    (show 0 ≤ b - 1 by omega)
  have hright := mul_lt_mul_of_pos_left (defect_cube_lower t ht) hb0
  have hp : 0 < t ^ 41 * (t - 33333 * b) + 32766 * t ^ 41 +
      567 * b * t ^ 40 * (t - 1) := by
    have hgap : 0 < t - 33333 * b := sub_pos.mpr hscale
    have hm : 0 ≤ t - 1 := by omega
    positivity
  have hmargin : (b - 1) * (t ^ 42 + 32766 * t ^ 41) <
      b * (t ^ 42 - 567 * t ^ 40) := by nlinarith only [hp]
  exact hleft.trans_lt (hmargin.trans hright)

/-- Every rational remainder coefficient below one fails at an explicit
member of the unrestricted arithmetic family. -/
theorem family_exceeds_smaller_remainder_coefficient (a b : ℤ)
    (hb : 0 < b) (hab : a < b) :
    ∃ t : ℤ, 14 ≤ t ∧ a * core t ^ 14 < b * defect t ^ 3 := by
  let t := 33333 * b + 14
  have ht : 14 ≤ t := by dsimp [t]; omega
  have hscale : 33333 * b < t := by dsimp [t]; omega
  have hmargin := rational_remainder_margin t b ht (by omega) hscale
  have hleft := mul_le_mul_of_nonneg_right (show a ≤ b - 1 by omega)
    (show 0 ≤ core t ^ 14 by positivity)
  exact ⟨t, ht, hleft.trans_lt hmargin⟩

/-- The smaller-coefficient violations occur at arbitrarily large parameters,
so the obstruction is asymptotic rather than a finite exceptional maximum. -/
theorem family_arbitrarily_large_remainder_ratio (a b B : ℤ)
    (hb : 0 < b) (hab : a < b) :
    ∃ t : ℤ, B ≤ t ∧ 14 ≤ t ∧ a * core t ^ 14 < b * defect t ^ 3 := by
  let t := 33333 * b + 14 + max B 0
  have ht : 14 ≤ t := by dsimp [t]; omega
  have hB : B ≤ t := by dsimp [t]; omega
  have hscale : 33333 * b < t := by dsimp [t]; omega
  have hmargin := rational_remainder_margin t b ht (by omega) hscale
  have hleft := mul_le_mul_of_nonneg_right (show a ≤ b - 1 by omega)
    (show 0 ≤ core t ^ 14 by positivity)
  exact ⟨t, hB, ht, hleft.trans_lt hmargin⟩

/-- The remainder coefficient one cannot be decreased uniformly in the same
unrestricted block-free arithmetic model as the upper bound. -/
theorem model_remainder_coefficient_lower_bound (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      b * (E ^ 3 - M ^ 5) ^ 3 ≤ a * M ^ 14) : b ≤ a := by
  by_contra hn
  obtain ⟨t, ht, hstrict⟩ :=
    family_exceeds_smaller_remainder_coefficient a b hb (lt_of_not_ge hn)
  let M := core t
  let d := t ^ 2 + 1
  let p := M + d
  let q := t * p + t + 1
  let E := t ^ 2 * p - 1
  have ht0 : 0 < t := by omega
  have hM : 3 ≤ M := by
    have ht2 : 0 ≤ t ^ 2 := by positivity
    have ht3 : 0 ≤ t ^ 3 := by positivity
    dsimp [M, core]
    omega
  have hd : 2 ≤ d := by dsimp [d]; nlinarith only [sq_nonneg (t - 1), ht]
  have hdM : d < M := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    dsimp [d, M, core]
    omega
  have hp0 : 0 < p := by dsimp [p]; omega
  have hqp : p < q := by
    have ht1 : 0 < t - 1 := by omega
    have hprod : 0 < (t - 1) * p := by positivity
    dsimp [q]
    nlinarith only [hprod, ht]
  have htp : t + 2 ≤ p := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [sq_nonneg (t - 1), ht]
    dsimp [p, M, d, core]
    omega
  have htquad : t + 1 ≤ t ^ 2 := by nlinarith only [sq_nonneg (t - 2), ht]
  have hmul := mul_le_mul_of_nonneg_right htquad hp0.le
  have hEq : q ≤ E := by dsimp [q, E]; nlinarith only [hmul, htp]
  have hE0 : 0 < E := (hp0.trans hqp).trans_le hEq
  have hidentity : E = M * (p + 1) - d * q := by
    dsimp [M, d, p, q, E, core]
    ring
  have hfree : BlockFree M p q E := by
    simpa [M, d, p, q, E, core, add_assoc] using
      General.sharp_family_block_free t (by omega)
  have hEformula : E = excess t := by dsimp [E, p, d, M, core, excess]; ring
  have hbound := huniform M d p q E hM hd hdM rfl hqp hidentity hE0 hfree hEq
  change a * M ^ 14 < b * (excess t ^ 3 - M ^ 5) ^ 3 at hstrict
  rw [← hEformula] at hstrict
  exact (not_lt_of_ge hbound) hstrict

#print axioms family_exceeds_smaller_remainder_coefficient
#print axioms family_arbitrarily_large_remainder_ratio
#print axioms model_remainder_coefficient_lower_bound

end WeirdAbundance.AsymptoticSharpness
