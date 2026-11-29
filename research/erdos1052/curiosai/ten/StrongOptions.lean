import ExtraChoices
import ConcentratedCut

/-! Restrict the candidate interval using the remaining two-adic budget. -/
namespace OMA.ComponentSearch

def strongCut (k U P Q : ℕ) (F used : List ℕ) : Bool :=
  impossibleAt k U P Q F 0 || capacityCut k U P Q 0 used F || concentrationCut k U P Q 0 used F

theorem strongCut_false {k lo P Q U : ℕ} {x : ℕ} {xs F used : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hQ : 0<Q) (hc : Q.Coprime P)
    (hs : F.toFinset ⊆ bases (x::xs)) (hu : ∀ y∈x::xs,U≤y) : strongCut k U P Q F used=false := by
  have hP := hQ.trans (below_target h hQ)
  have htwo (y : ℕ) (hy : y∈x::xs) (_ : y.minFac=2) : 2^0≤y := by
    simpa using (h.powers y hy).one_lt.le
  simp only [strongCut,impossibleAt_false_of_tail h hc hs hu 0 (by simp),
    capacityCut_false h hP.ne' hQ.ne' hc htwo hs hu,concentrationCut_false h hP.ne' hQ.ne' hc htwo hs hu,Bool.false_or]

def strongChoices (guess k lo P Q : ℕ) (F used : List ℕ) :=
  if k≤2 then extraChoices guess k lo P Q F used
  else
    let test := fun u => strongCut k u P Q F used
    let hi:=upper k P Q+1
    let u:=bisect test (Nat.log2 hi+1) lo hi
    if test u then some (candidates k lo (u-1) P F used) else none

theorem strongChoices_complete {guess k lo P Q x : ℕ} {F used xs values : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup) (hpr : primeList F)
    (hsub : F.toFinset ⊆ bases (x::xs)) (hc : Q.Coprime P) (hQ : 0<Q)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ used)
    (hout : strongChoices guess k lo P Q F used = some values) : x∈values := by
  unfold strongChoices at hout
  split at hout
  next => exact extraChoices_complete h hf hpr hsub hc hQ hp hout
  next =>
    dsimp only at hout
    split at hout
    next hcut =>
      rw [←Option.some.inj hout]
      apply candidates_complete h hf hsub (hQ.trans (below_target h hQ)).ne' hp
      let u:=bisect (fun u=>strongCut k u P Q F used) (Nat.log2 (upper k P Q+1)+1) lo (upper k P Q+1)
      change x≤u-1
      suffices x<u by omega
      by_contra! hu
      have hlow (y : ℕ) (hy : y∈x::xs) : u≤y := by
        rcases List.mem_cons.mp hy with rfl|hm
        · exact hu
        · exact hu.trans ((List.pairwise_cons.mp h.ordered).1 y hm).le
      have hh:=strongCut_false h hQ hc hsub hlow
      exact Bool.noConfusion (hh.symm.trans hcut)
    next => contradiction

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.strongChoices_complete
