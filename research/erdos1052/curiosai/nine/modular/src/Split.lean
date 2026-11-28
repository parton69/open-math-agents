import Verify

/-! Certifying prefix splits lets disjoint search subtrees be checked independently. -/
namespace OMA.ComponentSearch

def usable (minTwo lo : ℕ) (used : List ℕ) (x : ℕ) : Bool :=
  decide (lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x))

/-- Enumerate just the children, applying the same empty-node tests as reject. -/
def frontier (minTwo k lo P Q : ℕ) (used hints : List ℕ) : Option (List ℕ) :=
  if Q = 0 ∨ ¬ Q.Coprime P then none
  else if P ≤ Q then some []
  else
    let F := (hintRequired Q used hints).dedup
    if F.any (· ∈ used) || (k < F.length) || impossibleAt k lo P Q F minTwo then some []
    else (nextValues minTwo k lo P Q F hints).map (List.filter (usable minTwo lo used))

/-- Boolean goal for a single disjoint subtree. -/
def childReject (minTwo k P Q : ℕ) (used hints : List ℕ) (x : ℕ) : Bool :=
  let g := (P*x).gcd (Q*(x+1))
  reject minTwo k (x+1) (P*x/g) (Q*(x+1)/g) (used++[x.minFac]) (nextHints hints x)

/-- The frontier equality is independently kernel-decidable. A false-negative at
an unfinished node gives none and cannot discharge the premise. -/
theorem reject_of_split {minTwo k lo P Q : ℕ} {used hints values : List ℕ}
    (hw : frontier minTwo (k+1) lo P Q used hints = some values)
    (children : ∀ x ∈ values, childReject minTwo k P Q used hints x = true) :
    reject minTwo (k+1) lo P Q used hints = true := by
  unfold reject
  unfold frontier at hw
  split
  next h => simp [h] at hw
  next h =>
    simp only [if_neg h] at hw
    split
    next hle => rfl
    next hle =>
      simp only [if_neg hle] at hw
      dsimp only at hw ⊢
      split
      next => rfl
      next ht =>
        rw [if_neg ht] at hw
        split
        next he => simp [he] at hw
        next opts he =>
          simp only [he,Option.map_some,Option.some.injEq] at hw
          apply List.all_eq_true.mpr
          intro x hx
          split
          next hg =>
            apply children x
            rw [←hw]
            exact List.mem_filter.mpr ⟨hx,by exact decide_eq_true hg⟩
          next => rfl

/-- Check all child subtrees except the listed indices, which receive separate proofs. -/
def siblingsReject (minTwo k lo P Q : ℕ) (used hints skip : List ℕ) : Bool :=
  match frontier minTwo (k+1) lo P Q used hints with
  | none => false
  | some xs => xs.all (fun x => decide (x ∈ skip) || childReject minTwo k P Q used hints x)

/-- A compact split certificate names just the expensive sibling subtrees. -/
theorem reject_of_selected {minTwo k lo P Q : ℕ} {used hints skip : List ℕ}
    (siblings : siblingsReject minTwo k lo P Q used hints skip = true)
    (named : ∀ x ∈ skip, childReject minTwo k P Q used hints x = true) :
    reject minTwo (k+1) lo P Q used hints = true := by
  cases hw : frontier minTwo (k+1) lo P Q used hints with
  | none => simp [siblingsReject,hw] at siblings
  | some values =>
    apply reject_of_split hw
    intro x hx
    have ha : values.all (fun x => decide (x ∈ skip) || childReject minTwo k P Q used hints x) = true := by
      simpa only [siblingsReject,hw] using siblings
    by_cases hm : x ∈ skip
    · exact named x hm
    · simpa [hm] using List.all_eq_true.mp ha x hx

/-- A normalized child state can be checked without unfolding the recursive search. -/
def childState (P Q : ℕ) (used hints : List ℕ) (x : ℕ) :
    ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  let g := (P*x).gcd (Q*(x+1))
  (x+1,P*x/g,Q*(x+1)/g,used++[x.minFac],nextHints hints x)

theorem childReject_of_state {minTwo k P Q x lo' P' Q' : ℕ}
    {used hints used' hints' : List ℕ}
    (hn : childState P Q used hints x = (lo',P',Q',used',hints'))
    (hr : reject minTwo k lo' P' Q' used' hints' = true) :
    childReject minTwo k P Q used hints x = true := by
  simp only [childState,Prod.mk.injEq] at hn
  rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact hr

end OMA.ComponentSearch
