/-
Polynomial monotonicity certificates for the optimal abundance constant.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
All comparisons are integral cross-multiplications; no calculus is used.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace WeirdAbundance.OptimalMonotonicity

set_option maxHeartbeats 2000000

private lemma quadratic_coefficient (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 3*y ≤ 5*x) : 0 ≤ 10*x^2-3*y^2 := by
  have hp : 0 ≤ (5*x-3*y)*(5*x+3*y) :=
    mul_nonneg (by omega) (by positivity)
  nlinarith only [hp, sq_nonneg x]

private lemma cubic_coefficient (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 3*y ≤ 5*x) : 0 ≤ 10*x^3-y^3 := by
  have hp : 0 ≤ (5*x-3*y)*(25*x^2+15*x*y+9*y^2) :=
    mul_nonneg (by omega) (by positivity)
  have hc : 0 ≤ x^3 := pow_nonneg hx 3
  nlinarith only [hp, hc]

/-- An affine numerator cubed over an affine denominator to the fifth decreases
under the exact cross-multiplied derivative condition at the left endpoint. -/
theorem affine_cube_fifth_decreases (E0 M0 A t u : ℤ)
    (hE0 : 0 ≤ E0) (hM0 : 0 ≤ M0) (hA : 0 ≤ A) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hslope : 3*A*M0 ≤ 5*t*E0) :
    (E0+A*u)^3*M0^5 ≤ E0^3*(M0+t*u)^5 := by
  have hs : 3*(A*M0) ≤ 5*(t*E0) := by nlinarith only [hslope]
  have hc1 : 0 ≤ 5*t*E0-3*A*M0 := by omega
  have hc2 : 0 ≤ 10*(t*E0)^2-3*(A*M0)^2 :=
    quadratic_coefficient (t*E0) (A*M0) (by positivity) (by positivity) hs
  have hc3 : 0 ≤ 10*(t*E0)^3-(A*M0)^3 :=
    cubic_coefficient (t*E0) (A*M0) (by positivity) (by positivity) hs
  have hp1 : 0 ≤ E0^2*M0^4*(5*t*E0-3*A*M0)*u :=
    mul_nonneg (mul_nonneg (by positivity) hc1) hu
  have hp2 : 0 ≤ E0*M0^3*(10*(t*E0)^2-3*(A*M0)^2)*u^2 :=
    mul_nonneg (mul_nonneg (by positivity) hc2) (sq_nonneg u)
  have hp3 : 0 ≤ M0^2*(10*(t*E0)^3-(A*M0)^3)*u^3 :=
    mul_nonneg (mul_nonneg (sq_nonneg M0) hc3) (pow_nonneg hu 3)
  have hp4 : 0 ≤ 5*E0^3*M0*t^4*u^4 := by positivity
  have hp5 : 0 ≤ E0^3*t^5*u^5 := by positivity
  apply sub_nonneg.mp
  calc
    0 ≤ E0^2*M0^4*(5*t*E0-3*A*M0)*u +
        E0*M0^3*(10*(t*E0)^2-3*(A*M0)^2)*u^2 +
        M0^2*(10*(t*E0)^3-(A*M0)^3)*u^3 +
        5*E0^3*M0*t^4*u^4 + E0^3*t^5*u^5 := by omega
    _ = E0^3*(M0+t*u)^5-(E0+A*u)^3*M0^5 := by ring

private lemma endpoint_signs (t B : ℤ) (ht : 2 ≤ t) (hB : 1 ≤ B) :
    0 ≤ (t+2)*B^2+(t+1)*B-1 ∧ 0 < (t+1)*B+t ∧ 0 ≤ (t+1)*B-1 := by
  have ht0 : 0 < t := by omega
  have hB0 : 0 < B := by omega
  have hp : 1 ≤ (t+1)*B := by
    have h := mul_le_mul (show (1:ℤ) ≤ t+1 by omega) hB
      (by norm_num : (0:ℤ) ≤ 1) (show 0 ≤ t+1 by omega)
    simpa using h
  have hn : 0 ≤ (t+2)*B^2 := by positivity
  exact ⟨by omega, by positivity, by omega⟩

/-- Replacing d by its minimum B+1 can only increase the cubic/fifth ratio. -/
theorem d_endpoint (t B d : ℤ) (ht : 2 ≤ t) (hB : t+2 ≤ B) (hd : B+1 ≤ d) :
    (((t+1)*B-1)*d+B^2+B)^3*((t+1)*B+t)^5 ≤
      ((t+2)*B^2+(t+1)*B-1)^3*(t*d+B)^5 := by
  let E0 := (t+2)*B^2+(t+1)*B-1
  let M0 := (t+1)*B+t
  let A := (t+1)*B-1
  let u := d-B-1
  obtain ⟨hE0, hM0, hA⟩ := endpoint_signs t B ht (by omega)
  change 0 ≤ E0 at hE0
  change 0 < M0 at hM0
  change 0 ≤ A at hA
  have ht0 : 0 ≤ t := by omega
  have hB0 : 0 ≤ B := by omega
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hcoeff : 0 ≤ 2*t-3 := by omega
  have hp : 0 ≤ 2*t*A*(B+1)+(2*t-3)*B^2+(5*t+3)*B := by positivity
  have hid : 5*t*E0-3*A*M0 =
      2*t*A*(B+1)+(2*t-3)*B^2+(5*t+3)*B := by dsimp [E0,A,M0]; ring
  have hslope : 3*A*M0 ≤ 5*t*E0 := by rw [←hid] at hp; omega
  have h := affine_cube_fifth_decreases E0 M0 A t u hE0 hM0.le hA ht0 hu hslope
  have hE : E0+A*u = ((t+1)*B-1)*d+B^2+B := by dsimp [E0,A,u]; ring
  have hM : M0+t*u = t*d+B := by dsimp [M0,u]; ring
  simpa only [hE,hM,E0,M0] using h

/-- The endpoint quadratic over the square of its linear denominator increases. -/
theorem endpoint_square_ratio_increases (t B C : ℤ)
    (ht : 2 ≤ t) (hB : 1 ≤ B) (hBC : B ≤ C) :
    ((t+2)*B^2+(t+1)*B-1)*((t+1)*C+t)^2 ≤
      ((t+2)*C^2+(t+1)*C-1)*((t+1)*B+t)^2 := by
  have ht0 : 0 ≤ t := by omega
  have hB0 : 0 ≤ B := by omega
  have hC0 : 0 ≤ C := by omega
  have hslack : 0 ≤ C-B := by omega
  have hcoeff : 0 ≤ t^2+2*t-1 := by nlinarith [sq_nonneg t]
  have hp : 0 ≤ (C-B)*((t+1)*(t^2+2*t-1)*B*C +
      (t^3+3*t^2+2*t+1)*(B+C) + t*(t+1)*(t+2)) := by positivity
  apply sub_nonneg.mp
  calc
    0 ≤ (C-B)*((t+1)*(t^2+2*t-1)*B*C +
      (t^3+3*t^2+2*t+1)*(B+C) + t*(t+1)*(t+2)) := hp
    _ = ((t+2)*C^2+(t+1)*C-1)*((t+1)*B+t)^2 -
      ((t+2)*B^2+(t+1)*B-1)*((t+1)*C+t)^2 := by ring

/-- The endpoint cubic/fifth ratio increases with B. -/
theorem endpoint_ratio_increases (t B C : ℤ)
    (ht : 2 ≤ t) (hB : 1 ≤ B) (hBC : B ≤ C) :
    ((t+2)*B^2+(t+1)*B-1)^3*((t+1)*C+t)^5 ≤
      ((t+2)*C^2+(t+1)*C-1)^3*((t+1)*B+t)^5 := by
  let EB := (t+2)*B^2+(t+1)*B-1
  let EC := (t+2)*C^2+(t+1)*C-1
  let MB := (t+1)*B+t
  let MC := (t+1)*C+t
  obtain ⟨hEB,hMB,_⟩ := endpoint_signs t B ht hB
  change 0 ≤ EB at hEB
  change 0 < MB at hMB
  have hMC : 0 < MC := (endpoint_signs t C ht (by omega)).2.1
  have hMM : MB ≤ MC := by
    have h := mul_nonneg (show 0 ≤ t+1 by omega) (show 0 ≤ C-B by omega)
    dsimp [MB,MC]
    nlinarith only [h]
  have hcross : EB*MC^2 ≤ EC*MB^2 := endpoint_square_ratio_increases t B C ht hB hBC
  have hp := pow_le_pow_left₀ (show 0 ≤ EB*MC^2 by positivity) hcross 3
  have hp' : EB^3*MC^6 ≤ EC^3*MB^6 := by
    simpa only [mul_pow, ←pow_mul] using hp
  have hl : 0 ≤ EB^3*MC^5 := by positivity
  have hm := mul_le_mul_of_nonneg_left hMM hl
  have hgoal : (EB^3*MC^5)*MB ≤ (EC^3*MB^5)*MB := by
    calc
      (EB^3*MC^5)*MB ≤ (EB^3*MC^5)*MC := hm
      _ = EB^3*MC^6 := by ring
      _ ≤ EC^3*MB^6 := hp'
      _ = (EC^3*MB^5)*MB := by ring
  exact le_of_mul_le_mul_right hgoal hMB

end WeirdAbundance.OptimalMonotonicity
