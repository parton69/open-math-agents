import Mathlib

/-!
# Stable fixed point and domain escape for the three-coordinate recursion

Source: https://mathoverflow.net/questions/234449/can-the-following-system-of-equations-be-solved-analytically-in-a-closed-form
Credit: @parton69

Write `s_i = √v_i`. If every `s_i` is between `19/20` and `21/20`, the
source's update preserves `[2/5,3/5]^3` and is a contraction there with
constant `5/7` in the maximum metric. It has a unique fixed point in that
cube, and every orbit started there converges to it.

The larger empirically tested interval `1/5 < v_i < 5` permits domain
escape. Taking all `s_i = 5/11` sends the midpoint to `(7/8,7/8,7/8)`,
then makes the first coordinate `65/64`. The translation of each scalar
update is checked directly on its positive square-root domain.
-/

namespace OMA.S_mo_234449

open Filter Set Function
open scoped NNReal Topology

abbrev Point := ℝ × ℝ × ℝ

def J : Set ℝ := Icc (2 / 5) (3 / 5)

def Cube : Set Point := J ×ˢ (J ×ˢ J)

noncomputable def scale (s y z : ℝ) : ℝ :=
  s * Real.sqrt (z / y)

noncomputable def update (s y z : ℝ) : ℝ :=
  (1 + z - scale s y z * y) / (1 + scale s y z)

noncomputable def step (s : Point) (a : Point) : Point :=
  (update s.1 a.2.1 a.2.2, update s.2.1 a.1 (1 - a.2.2),
    update s.2.2 (1 - a.1) (1 - a.2.1))

noncomputable def mid : Point := (1 / 2, 1 / 2, 1 / 2)

def Parameters : Set Point := Icc (19/20) (21/20) ×ˢ (Icc (19/20) (21/20) ×ˢ Icc (19/20) (21/20))

theorem main :
    (∀ (s y z : ℝ), 0 < y → 0 ≤ z →
      update s y z = (1+z-Real.sqrt (y*z)*s)/(1+Real.sqrt (z/y)*s)) ∧
    (∀ s ∈ Parameters, MapsTo (step s) Cube Cube ∧
      (∀ a ∈ Cube, ∀ b ∈ Cube, dist (step s a) (step s b) ≤ (5/7) * dist a b) ∧
      ∃ b ∈ Cube, step s b = b ∧ (∀ b' ∈ Cube, step s b' = b' → b' = b) ∧
        ∀ a ∈ Cube, Tendsto (fun n : ℕ => (step s)^[n] a) atTop (𝓝 b)) ∧
    (1 / 5 < (5 / 11 : ℝ)^2 ∧ (5 / 11 : ℝ)^2 < 5 ∧
      step (5 / 11, 5 / 11, 5 / 11) mid = (7 / 8, 7 / 8, 7 / 8) ∧
      ((step (5 / 11, 5 / 11, 5 / 11))^[2] mid).1 = 65 / 64) := by
  sorry

end OMA.S_mo_234449
