import Mathlib

open Complex Filter Set
open scoped Topology

/-!
MathOverflow 334606 asks whether the exponential of a logarithmic theta integral can be
a linear combination of two entire theta products. The proposed identity already fails
at integer shifts, even on the real axis. The local meromorphic obstruction applies
when only one endpoint is a theta zero.
See https://mathoverflow.net/questions/334606/.
-/

namespace OMA.S_mo_334606

noncomputable def theta (z : ℂ) : ℂ := jacobiTheta₂ z I

noncomputable def phi (z : ℂ) : ℂ :=
  -I * Complex.exp (-(Real.pi : ℂ)/4+I*(Real.pi : ℂ)*z) * theta (z+(1+I)/2)

noncomputable def numerator (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((2/(a:ℂ)) * ∫ x in (0 : ℝ)..a, Complex.log (theta (z+(x:ℂ))))

noncomputable def combination (b c a z : ℂ) : ℂ :=
  b * theta z * theta (z+a) + c * phi z * phi (z+a)

theorem main :
    ∀ n : ℤ, n ≠ 0 →
      (∀ b c : ℂ, ¬ (∀ z : ℝ, numerator (n:ℝ) z = combination b c n z)) ∧
      (∀ (g u v : ℂ → ℂ) (z c : ℂ), c ≠ 0 →
        MeromorphicAt g z → MeromorphicAt u z →
        meromorphicOrderAt u z ≠ 0 → meromorphicOrderAt u z ≠ ⊤ →
        AnalyticAt ℂ v z → v z ≠ 0 →
        ¬ (deriv (logDeriv g) =ᶠ[𝓝[≠] z] fun w => c*(logDeriv v w-logDeriv u w))) := by
  sorry

end OMA.S_mo_334606
