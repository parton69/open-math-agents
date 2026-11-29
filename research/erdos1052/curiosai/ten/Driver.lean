import Candidates
import LastTwo
import Endpoints
import SharpCut

namespace OMA.ComponentSearch

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then hi else
      let mid := (lo+hi)/2
      if test mid then bisect test fuel lo mid else bisect test fuel mid hi

def endBound (k lo P Q : ℕ) (F : List ℕ) (minTwo : ℕ) :=
  let hi := upper k P Q + 1
  bisect (fun x => impossibleAt k x P Q F minTwo) (Nat.log2 hi+1) lo hi

def nextValues (minTwo k lo P Q : ℕ) (F hints : List ℕ) : Option (List ℕ) :=
  if k = 1 then some [Q/(P-Q)]
  else if k = 2 then
    lastTwo P Q ((hints.find? (fun p => Q % p == 0 && decide p.Prime)).getD 2)
  else
    let u := endBound k lo P Q F minTwo
    if impossibleAt k u P Q F minTwo then some (candidates k lo (u-1) P F hints)
    else none

theorem nextValues_complete {minTwo k lo P Q x : ℕ} {F hints used xs values : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup)
    (hsub : F.toFinset ⊆ bases (x::xs))
    (hc : Q.Coprime P) (hQ : 0 < Q) (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints)
    (h2 : ∀ y ∈ x::xs, y.minFac = 2 → minTwo ≤ y)
    (hout : nextValues minTwo k lo P Q F hints = some values) : x ∈ values := by
  have hlt := below_target h hQ
  have hl := h.length_eq
  unfold nextValues at hout
  split at hout
  next h1 =>
    have hn : xs=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    subst xs
    have hb : Q*(x+1)=P*x := by simpa using h.balance
    have he := (OMA.UnitaryEndpoints.one_remaining hlt hb).2
    simp [← Option.some.inj hout,he]
  next =>
    split at hout
    next h2 =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        have hn : ys=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        subst ys
        apply lastTwo_complete hQ hlt hc.symm (h.powers _ (by simp)) (h.powers _ (by simp))
          (List.pairwise_cons.mp h.ordered |>.1 y (by simp)) _ hout
        simpa [mul_assoc] using h.balance
    next =>
      dsimp only at hout
      split at hout
      next hh =>
        rw [← Option.some.inj hout]
        apply candidates_complete h hf hsub (by omega) hp
        let u := endBound k lo P Q F minTwo
        suffices x < u by omega
        by_contra! hxu
        have hu : ∀ y ∈ x::xs, u ≤ y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | ht
          · exact hxu
          · exact hxu.trans ((List.pairwise_cons.mp h.ordered).1 y ht).le
        have := impossibleAt_false_of_tail h hc hsub hu minTwo h2
        simp [u,hh] at this
      next => simp at hout

end OMA.ComponentSearch
