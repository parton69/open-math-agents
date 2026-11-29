import Cert

/-! Proof combinators for separately checking branches of a finite successor certificate. -/
namespace OMA.UnitaryForest

def Impossible (z : ℕ) (K : ℚ) (admit : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ P : Finset ℕ, Ctx P z → 0 ≤ K → 2 ≤ K * ∏ p ∈ P, weight p →
    (∏ p ∈ P, weight p) < 2 → (∀ p ∈ P, admit p = true) → St P X N → False

namespace Impossible
variable {z N U J : ℕ} {K : ℚ} {admit : ℕ → Bool} {X : List ℕ}

theorem stop (J : ℕ) (h : lowOk z K X N J = true) : Impossible z K admit X N :=
  fun _ C hK hlo _ _ S => low C hK hlo S h

theorem move (U : ℕ) (h : jumpOk X U = true) (t : Impossible z K admit X U) :
    Impossible z K admit X N := fun P C hK hlo hi had S => t P C hK hlo hi had (jump C hi S h)

theorem skip (U : ℕ) (h : winOk z admit X N U = true) (t : Impossible z K admit X U) :
    Impossible z K admit X N := fun P C hK hlo hi had S => t P C hK hlo hi had (window C had S h)

theorem cases (h : N ∉ X) (yes : Impossible z K admit (N::X) (N+1))
    (no : Impossible z K admit X (N+1)) : Impossible z K admit X N := by
  intro P C hK hlo hi had S
  by_cases hm : N∈P
  · apply yes P C hK hlo hi had
    refine ⟨fun p hp => ?_,List.nodup_cons.mpr ⟨h,S.nd⟩, fun q hq hN => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hq
      · exact hm
      · exact S.subset _ hq
    · by_cases e : q=N
      · simp [e]
      · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
  · apply no P C hK hlo hi had
    refine ⟨S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
    have : q≠N := fun h => hm (h ▸ hq)
    omega

end Impossible
end OMA.UnitaryForest
