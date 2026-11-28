import EvenCore

/-! Candidate generation for odd suffixes from previously verified prime bases. -/
namespace OMA.ComponentSearch

def evenChoices (guess k lo P Q : ℕ) (F used : List ℕ) : Option (List ℕ) :=
  if k=1 then some [Q/(P-Q)]
  else if k=2 then twoKnown P Q F
  else
    let u := if guess=0 then endBound k lo P Q F 0 else guess
    if impossibleAt k u P Q F 0 then some (candidates k lo (u-1) P F used)
    else none

theorem evenChoices_complete {guess k lo P Q x : ℕ} {F used xs values : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup) (hpr : primeList F)
    (hsub : F.toFinset ⊆ bases (x::xs)) (hc : Q.Coprime P) (hQ : 0 < Q)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ used)
    (hout : evenChoices guess k lo P Q F used = some values) : x ∈ values := by
  have hlt := below_target h hQ
  have hl := h.length_eq
  unfold evenChoices at hout
  split at hout
  next h1 =>
    have hn : xs=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    subst xs
    have he := (OMA.UnitaryEndpoints.one_remaining hlt (show Q*(x+1)=P*x by simpa using h.balance)).2
    simp [← Option.some.inj hout,he]
  next h1 =>
    split at hout
    next h2 =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        have hn : ys=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        subst ys
        apply twoKnown_complete hQ hlt hc.symm (h.powers _ (by simp)) (h.powers _ (by simp))
          (List.pairwise_cons.mp h.ordered |>.1 y (by simp)) _ hpr hout
        simpa [mul_assoc] using h.balance
    next h2 =>
      let u := if guess=0 then endBound k lo P Q F 0 else guess
      change (if impossibleAt k u P Q F 0 then some (candidates k lo (u-1) P F used) else none) = some values at hout
      split at hout
      next hh =>
        rw [← Option.some.inj hout]
        apply candidates_complete h hf hsub (by omega) hp
        suffices x < u by omega
        by_contra! hxu
        have hu : ∀ y ∈ x::xs, u ≤ y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | ht
          · exact hxu
          · exact hxu.trans ((List.pairwise_cons.mp h.ordered).1 y ht).le
        have := impossibleAt_false_of_tail h hc hsub hu 0 (by simp)
        simp [hh] at this
      next => contradiction

end OMA.ComponentSearch
