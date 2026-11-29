import EvenChoices

/-! A bounded scan for a two-component endpoint with an unfactored denominator. -/
namespace OMA.ComponentSearch

def pairFilter (P Q x : ℕ) : Bool :=
  let A := P*x-Q*(x+1)
  decide (0 < A ∧ Q*(x+1)%A=0 ∧ x < Q*(x+1)/A)

def extraChoices (guess k lo P Q : ℕ) (F used : List ℕ) : Option (List ℕ) :=
  match evenChoices guess k lo P Q F used with
  | some vals => some vals
  | none =>
    let hi := 2*P/(P-Q)+1
    if k=2 ∧ hi≤lo+30000 ∧ Q*(hi+1)^2 < P*hi^2 then
      some ((List.range' lo (hi-lo)).filter (pairFilter P Q))
    else none

theorem extraChoices_complete {guess k lo P Q x : ℕ} {F used xs values : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup) (hpr : primeList F)
    (hsub : F.toFinset ⊆ bases (x::xs)) (hc : Q.Coprime P) (hQ : 0<Q)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ used)
    (hout : extraChoices guess k lo P Q F used = some values) : x∈values := by
  cases he : evenChoices guess k lo P Q F used with
  | some vals =>
    have eq := Option.some.inj (by simpa [extraChoices,he] using hout : some vals=some values)
    exact eq ▸ evenChoices_complete h hf hpr hsub hc hQ hp he
  | none =>
    simp only [extraChoices,he] at hout
    split at hout
    next hh =>
      obtain ⟨hk,_,hcut⟩ := hh
      subst k
      have hx := cutoff h hcut
      have hlen := h.length_eq
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
        have hh : ys=[] := by simpa using hlen
        subst ys
        have hxy := (List.pairwise_cons.mp h.ordered).1 y (by simp)
        have hbal : (P*x)*y=(Q*(x+1))*y+Q*(x+1) := by
          have hb := h.balance
          simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at hb
          nlinarith only [hb]
        have hpos : 0<Q*(x+1) := Nat.mul_pos hQ (by omega)
        have hg : Q*(x+1)<P*x := by
          by_contra! hle
          have := Nat.mul_le_mul_right y hle
          omega
        have heq : (P*x-Q*(x+1))*y=Q*(x+1) := by rw [Nat.sub_mul]; omega
        have hdiv : Q*(x+1)/(P*x-Q*(x+1))=y :=
          Nat.div_eq_of_eq_mul_right (Nat.sub_pos_of_lt hg) heq.symm
        rw [←Option.some.inj hout,List.mem_filter]
        refine ⟨List.mem_range'_1.mpr ⟨h.floor x (by simp),by omega⟩,?_⟩
        apply decide_eq_true
        refine ⟨Nat.sub_pos_of_lt hg,?_,hdiv ▸ hxy⟩
        exact Nat.mod_eq_zero_of_dvd ⟨y,heq.symm⟩
    next => contradiction

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.extraChoices_complete
