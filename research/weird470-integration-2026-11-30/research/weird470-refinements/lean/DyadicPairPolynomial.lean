import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounded cubic-polynomial reduction for paired near-cube cores

For every fixed integer scale A≥2, simultaneous near-cube obstructions at
M and A³(M+1)-1 force M+1 to be a value of one of finitely many explicitly
bounded rational cubic polynomials. The quadratic coefficient is strictly
less than three. This file proves only the elementary reduction. It does
not postulate, import as an axiom, or prove an S-unit finiteness theorem.

To keep this arithmetic check independent of the much larger weird-number
imports, its predicate is restated verbatim and the two elementary helper
proofs below are copied from the frozen NearCubeSuccessor/NearCubeSpacing
modules. Those copied helpers are not claimed as new results in this file.
-/

namespace WeirdAbundance.DyadicPairPolynomial

def CoreObstruction (M : ℤ) : Prop :=
  ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
    t^3+t^2+t ≤ M ∧ M^2 < (t*(t+1))^3

private lemma successor_between_even_cubes {M t : ℤ} (ht : 2 ≤ t)
    (low : t^3+t^2+t ≤ M) (high : M^2 < (t*(t+1))^3) :
    (2*t)^3 < 8*M+7 ∧ 8*M+7 < (2*t+1)^3 := by
  have ht0 : 0 ≤ t := by omega
  constructor
  · nlinarith only [low, sq_nonneg t, ht]
  · let A : ℤ := 8*t^3+12*t^2+6*t-6
    have hA0 : 0 ≤ A := by
      dsimp [A]
      have ht3 : 0 ≤ t^3 := by positivity
      nlinarith only [ht3, sq_nonneg t, ht]
    have hu : 0 ≤ t-2 := by omega
    have hpositive : 0 < 48*(t-2)^4+368*(t-2)^3+
        948*(t-2)^2+840*(t-2)+100 := by positivity
    have identity : A^2-64*(t*(t+1))^3 =
        48*(t-2)^4+368*(t-2)^3+948*(t-2)^2+840*(t-2)+100 := by
      dsimp [A]
      ring
    have hstrict : 64*(t*(t+1))^3 < A^2 := by
      nlinarith only [identity, hpositive]
    by_contra! h
    have hAM : A ≤ 8*M := by dsimp [A]; nlinarith only [h]
    have hpow := pow_le_pow_left₀ hA0 hAM 2
    nlinarith only [hpow, high, hstrict]

private lemma quotient_bounds {M t s : ℤ} (ht : 2 ≤ t) (hMs : M=t*s)
    (low : t^3+t^2+t ≤ M) (high : M^2 < (t*(t+1))^3) :
    t^2+t+1 ≤ s ∧ s^2 < t*(t+1)^3 ∧ 2*s < 2*t^2+3*t+1 := by
  have ht0 : 0 < t := by omega
  have slow : t^2+t+1 ≤ s := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h ht0
    nlinarith only [hm, hMs, low]
  have shigh : s^2 < t*(t+1)^3 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    rw [hMs] at high
    nlinarith only [hm, high]
  refine ⟨slow, shigh, ?_⟩
  by_contra! h
  have hpos : 0 ≤ 2*t^2+3*t+1 := by positivity
  have hm := pow_le_pow_left₀ hpos h 2
  have hsq : 0 < (t+1)^2 := by positivity
  nlinarith only [hm, shigh, hsq]

lemma near_cube_fraction_window {M t : ℤ} (ht : 2 ≤ t)
    (low : t^3+t^2+t ≤ M) (high : M^2 < (t*(t+1))^3) :
    (3*t+1)^3 < 27*(M+1) ∧ 8*(M+1) < (2*t+1)^3 := by
  constructor
  · nlinarith only [low, ht]
  · have hh := (successor_between_even_cubes ht low high).2
    have hle : 8*(M+1) ≤ (2*t+1)^3 := by omega
    have hodd : ((2*t+1)^3)%2=1 := by
      rw [show (2*t+1)^3=2*(4*t^3+6*t^2+3*t)+1 by ring]
      omega
    omega

lemma paired_root_offset_bounds {M N A t u : ℤ}
    (hA : 2 ≤ A) (ht : 2 ≤ t) (hu : 2 ≤ u)
    (low : t^3+t^2+t ≤ M) (high : M^2 < (t*(t+1))^3)
    (ulow : u^3+u^2+u ≤ N) (uhigh : N^2 < (u*(u+1))^3)
    (hN : N=A^3*(M+1)-1) :
    2*A-3 < 6*(u-A*t) ∧ 6*(u-A*t) < 3*A-2 := by
  have hA0 : 0 < A := by omega
  have ht0 : 0 ≤ t := by omega
  have hu0 : 0 ≤ u := by omega
  obtain ⟨hl, hh⟩ := near_cube_fraction_window ht low high
  obtain ⟨hNl, hNh⟩ := near_cube_fraction_window hu ulow uhigh
  constructor
  · have lhs := mul_lt_mul_of_pos_left hl (show 0 < 8*A^3 by positivity)
    have rhs := mul_lt_mul_of_pos_left hNh (by norm_num : (0 : ℤ)<27)
    rw [hN] at rhs
    have cubes : (2*A*(3*t+1))^3 < (6*u+3)^3 := by
      nlinarith only [lhs, rhs]
    have bases : 2*A*(3*t+1) < 6*u+3 := by
      by_contra! h
      have hp := pow_le_pow_left₀ (show 0 ≤ 6*u+3 by omega) h 3
      exact (not_lt_of_ge hp) cubes
    nlinarith only [bases]
  · have lhs := mul_lt_mul_of_pos_left hNl (by norm_num : (0 : ℤ)<8)
    have rhs := mul_lt_mul_of_pos_left hh (show 0 < 27*A^3 by positivity)
    rw [hN] at lhs
    have cubes : (6*u+2)^3 < (3*A*(2*t+1))^3 := by
      nlinarith only [lhs, rhs]
    have bases : 6*u+2 < 3*A*(2*t+1) := by
      by_contra! h
      have hp := pow_le_pow_left₀ (show 0 ≤ 3*A*(2*t+1) by positivity) h 3
      exact (not_lt_of_ge hp) cubes
    nlinarith only [bases]

lemma bounded_coefficient {A b t e c : ℤ}
    (hA : 2 ≤ A) (hb : 0 < b) (hbA : b < A) (ht : 2 ≤ t)
    (he0 : 0 ≤ e) (he : e ≤ 2*t)
    (eq : (A*t+b)*c=A^2*b*e-A*b^2*t-A^3+1) :
    -A^2-b^2 < c ∧ c < 2*A*b ∧ c+b^2 < 3*A*b := by
  have hA0 : 0 ≤ A := by omega
  have hb0 : 0 ≤ b := by omega
  have ht0 : 0 ≤ t := by omega
  have factor : 0 ≤ A*t+b := by positivity
  have low : -A^2-b^2 < c := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h factor
    have hAe : 0 ≤ A^2*b*e := by positivity
    have hb3 : 0 ≤ b^3 := by positivity
    have hAb : 0 ≤ A^2*b := by positivity
    have htA := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega)
      (show 0 ≤ A^3 by positivity)
    nlinarith only [hm, hAe, hb3, hAb, htA, eq]
  have high : c < 2*A*b := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h factor
    have heM := mul_le_mul_of_nonneg_left he (show 0 ≤ A^2*b by positivity)
    have hAb : 0 ≤ A*b^2 := by positivity
    have hAbt : 0 ≤ A*b^2*t := by positivity
    have hA3 : 8 ≤ A^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hA 3
      norm_num at this
      exact this
    nlinarith only [hm, heM, hAb, hAbt, hA3, eq]
  refine ⟨low, high, ?_⟩
  have hbsq := mul_lt_mul_of_pos_left hbA hb
  nlinarith only [high, hbsq]

/-- Both witnesses produce a bounded polynomial index and a cleared-denominator
cubic identity. The coefficient bounds are uniform in M and N for fixed A. -/
theorem paired_cores_bounded_polynomial {M N A : ℤ}
    (hA : 2 ≤ A) (hM : CoreObstruction M) (hNcore : CoreObstruction N)
    (hN : N=A^3*(M+1)-1) :
    ∃ t b c : ℤ, 2 ≤ t ∧ 0 < b ∧ b < A ∧
      -A^2-b^2 < c ∧ c < 2*A*b ∧ c+b^2 < 3*A*b ∧
      A^2*b*(M+1) = A^2*b*t^3 + A*(c+b^2)*t^2 +
        (b*c+A^3-1)*t + A^2*b := by
  obtain ⟨t, ht, _, tdiv, low, high⟩ := hM
  obtain ⟨u, hu, _, udiv, ulow, uhigh⟩ := hNcore
  obtain ⟨s, hMs⟩ := tdiv
  obtain ⟨r, hNr⟩ := udiv
  obtain ⟨slow, _, supper⟩ := quotient_bounds ht hMs low high
  obtain ⟨offsetlow, offsethigh⟩ :=
    paired_root_offset_bounds hA ht hu low high ulow uhigh hN
  let b := u-A*t
  have hb : 0 < b := by dsimp [b]; omega
  have hbA : b < A := by dsimp [b]; omega
  have ueq : u=A*t+b := by dsimp [b]; ring
  let e := s-t^2
  have he0 : 0 ≤ e := by dsimp [e]; nlinarith only [slow, ht]
  have he : e ≤ 2*t := by dsimp [e]; nlinarith only [supper, ht]
  let c := A^2*s-A*b*t-r
  have hr : (A*t+b)*r=A^3*(t*s+1)-1 := by
    rw [← ueq, ← hMs, ← hN]
    exact hNr.symm
  have equation : (A*t+b)*c=A^2*b*e-A*b^2*t-A^3+1 := by
    dsimp [c,e]
    nlinarith only [hr]
  obtain ⟨clow, chigh, cquad⟩ := bounded_coefficient hA hb hbA ht he0 he equation
  refine ⟨t,b,c,ht,hb,hbA,clow,chigh,cquad,?_⟩
  have hmul := congrArg (fun z : ℤ => z*t) equation
  dsimp [e] at hmul
  rw [hMs]
  nlinarith only [hmul]

#print axioms paired_cores_bounded_polynomial

end WeirdAbundance.DyadicPairPolynomial
