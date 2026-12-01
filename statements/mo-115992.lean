import Mathlib

/-!
# Uniform bound for incomplete weighted shifted-Legendre integrals

Source: https://mathoverflow.net/questions/115992/upper-bound-on-integrals-of-legendre-polynomials
Credit: @parton69

For every natural `m < n`, the absolute weighted integral from zero to
`x ∈ [0,1]` is at most `x^m / √(n(n+1))`. In particular its supremum
on the source's open interval is at most `1 / √(n(n+1))`, which is
strictly smaller than `1 / (m+1)`.

Mathlib uses the shifted polynomial normalized to `1` at `x = 0`. The
alternative convention normalized at `x = 1` differs by `(-1)^n`, which
leaves this absolute integral unchanged.
-/

namespace OMA.S_mo_115992

open Polynomial
open scoped Interval

noncomputable def poly (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

noncomputable def eigenvalue (n : ℕ) : ℝ := (n : ℝ) * (n + 1)

theorem main : ∀ (n m : ℕ), m < n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |∫ t in (0 : ℝ)..x, (poly n).eval t * t^m| ≤ x^m / Real.sqrt (eigenvalue n) := by
  sorry

end OMA.S_mo_115992
