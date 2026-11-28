import Split
/-! Combine numerical branch verification with independent symbolic impossibility proofs. -/
namespace OMA.ComponentSearch

def Live (minTwo k lo P Q : ℕ) (used hints : List ℕ) : Prop :=
  ∃ xs, Tail k lo P Q used xs ∧
    (∀ y ∈ xs, y.minFac = 2 → minTwo ≤ y) ∧
    ∀ p, p.Prime → p ∣ P → p ∈ hints

def ChildLive (minTwo k P Q : ℕ) (used hints : List ℕ) (x : ℕ) : Prop :=
  let g := (P*x).gcd (Q*(x+1))
  Live minTwo k (x+1) (P*x/g) (Q*(x+1)/g) (used++[x.minFac]) (nextHints hints x)

theorem not_live_of_reject {minTwo k lo P Q : ℕ} {used hints : List ℕ}
    (hw : reject minTwo k lo P Q used hints = true) : ¬ Live minTwo k lo P Q used hints := by
  rintro ⟨xs,ht,hfloor,hpr⟩
  have hf := reject_sound ht hfloor hpr
  simp [hf] at hw

theorem live_forces_child {minTwo k lo P Q : ℕ} {used hints values : List ℕ}
    (h0 : Live minTwo (k+1) lo P Q used hints)
    (hw : frontier minTwo (k+1) lo P Q used hints = some values) :
    ∃ x ∈ values, ChildLive minTwo k P Q used hints x := by
  obtain ⟨xs,h,h2,hp⟩ := h0
  obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro he; have := h.length_eq; simp_all)
  unfold frontier at hw
  split at hw
  next => contradiction
  next ht =>
    push Not at ht
    have hQ : 0 < Q := Nat.pos_of_ne_zero ht.1
    have hlt := below_target h hQ
    simp only [not_le.mpr hlt, ↓reduceIte] at hw
    let F := (hintRequired Q used hints).dedup
    have hF : F.toFinset ⊆ bases (x::ys) := by
      intro p hm
      exact hintRequired_subset (hints := hints) h ht.2 ht.1 (by simpa [F] using hm)
    have hn : F.Nodup := List.nodup_dedup _
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
    have hdis : F.any (· ∈ used) = false := by
      apply List.any_eq_false.mpr
      intro p hm
      simpa using disjoint_old hF h.distinct p (List.mem_toFinset.mpr hm)
    have himp := impossibleAt_false_of_tail h ht.2 hF h.floor minTwo h2
    change (if F.any (· ∈ used) || decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F minTwo then _ else _) = some values at hw
    simp only [hdis, Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,
      ↓reduceIte] at hw
    change (nextValues minTwo (k+1) lo P Q F hints).map _ = some values at hw
    cases hc : nextValues minTwo (k+1) lo P Q F hints with
    | none => simp [hc] at hw
    | some opts =>
      simp only [hc,Option.map_some,Option.some.injEq] at hw
      have hx := nextValues_complete h hn hF ht.2 hQ hp h2 hc
      have ⟨hpp,hlow,hbase⟩ := next_primepow h
      refine ⟨x, ?_, ?_⟩
      · rw [←hw]
        apply List.mem_filter.mpr
        exact ⟨hx,decide_eq_true ⟨hlow,hpp,hbase,h2 x List.mem_cons_self⟩⟩
      · let g := (P*x).gcd (Q*(x+1))
        have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hQ (by omega))
        have hhP : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hhQ : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        refine ⟨ys,tail_step h hg hhP hhQ,fun y hy => h2 y (List.mem_cons_of_mem _ hy),?_⟩
        intro r hr hd
        have hdiv : r ∣ P*x := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        rcases hr.dvd_mul.mp hdiv with hd | hd
        · simp [nextHints,hp r hr hd]
        · simp [nextHints,base_of_dvd_component hr hpp hd]

theorem not_live_of_children {minTwo k lo P Q : ℕ} {used hints values : List ℕ}
    (hw : frontier minTwo (k+1) lo P Q used hints = some values)
    (hn : ∀ x ∈ values, ¬ ChildLive minTwo k P Q used hints x) :
    ¬ Live minTwo (k+1) lo P Q used hints := by
  intro hl
  obtain ⟨x,hx,hnxt⟩ := live_forces_child hl hw
  exact hn x hx hnxt

/-- Suffix invariant retaining the identity of the list of components. -/
def Tracks (minTwo k lo P Q : ℕ) (used hints xs : List ℕ) : Prop :=
  Tail k lo P Q used xs ∧ (∀ y ∈ xs, y.minFac = 2 → minTwo ≤ y) ∧
    ∀ p, p.Prime → p ∣ P → p ∈ hints

def ChildTracks (minTwo k P Q : ℕ) (used hints : List ℕ) (x : ℕ) (ys : List ℕ) : Prop :=
  let g := (P*x).gcd (Q*(x+1))
  Tracks minTwo k (x+1) (P*x/g) (Q*(x+1)/g) (used++[x.minFac]) (nextHints hints x) ys

theorem tracks_child_of_frontier {minTwo k lo P Q x : ℕ} {used hints ys values : List ℕ}
    (h0 : Tracks minTwo (k+1) lo P Q used hints (x::ys))
    (hw : frontier minTwo (k+1) lo P Q used hints = some values) :
    x ∈ values ∧ ChildTracks minTwo k P Q used hints x ys := by
  obtain ⟨h,h2,hp⟩ := h0
  unfold frontier at hw
  split at hw
  next => contradiction
  next ht =>
    push Not at ht
    have hQ : 0 < Q := Nat.pos_of_ne_zero ht.1
    have hlt := below_target h hQ
    simp only [not_le.mpr hlt, ↓reduceIte] at hw
    let F := (hintRequired Q used hints).dedup
    have hF : F.toFinset ⊆ bases (x::ys) := by
      intro p hm
      exact hintRequired_subset (hints := hints) h ht.2 ht.1 (by simpa [F] using hm)
    have hn : F.Nodup := List.nodup_dedup _
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
    have hdis : F.any (· ∈ used) = false := by
      apply List.any_eq_false.mpr
      intro p hm
      simpa using disjoint_old hF h.distinct p (List.mem_toFinset.mpr hm)
    have himp := impossibleAt_false_of_tail h ht.2 hF h.floor minTwo h2
    change (if F.any (· ∈ used) || decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F minTwo then _ else _) = some values at hw
    simp only [hdis, Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,
      ↓reduceIte] at hw
    change (nextValues minTwo (k+1) lo P Q F hints).map _ = some values at hw
    cases hc : nextValues minTwo (k+1) lo P Q F hints with
    | none => simp [hc] at hw
    | some opts =>
      simp only [hc,Option.map_some,Option.some.injEq] at hw
      have hx := nextValues_complete h hn hF ht.2 hQ hp h2 hc
      have ⟨hpp,hlow,hbase⟩ := next_primepow h
      refine ⟨?_, ?_⟩
      · rw [←hw]
        apply List.mem_filter.mpr
        exact ⟨hx,decide_eq_true ⟨hlow,hpp,hbase,h2 x List.mem_cons_self⟩⟩
      · let g := (P*x).gcd (Q*(x+1))
        have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hQ (by omega))
        have hhP : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hhQ : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        refine ⟨tail_step h hg hhP hhQ,fun y hy => h2 y (List.mem_cons_of_mem _ hy),?_⟩
        intro r hr hd
        have hdiv : r ∣ P*x := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        rcases hr.dvd_mul.mp hdiv with hd | hd
        · simp [nextHints,hp r hr hd]
        · simp [nextHints,base_of_dvd_component hr hpp hd]

theorem tracks_step {minTwo k lo P Q x : ℕ} {used hints ys skip : List ℕ}
    (h0 : Tracks minTwo (k+1) lo P Q used hints (x::ys))
    (hw : siblingsReject minTwo k lo P Q used hints skip = true) :
    x ∈ skip ∧ ChildTracks minTwo k P Q used hints x ys := by
  cases hf : frontier minTwo (k+1) lo P Q used hints with
  | none => simp [siblingsReject,hf] at hw
  | some values =>
    have ⟨hm,ht⟩ := tracks_child_of_frontier h0 hf
    refine ⟨?_,ht⟩
    by_contra hy
    simp only [siblingsReject,hf] at hw
    have hc : childReject minTwo k P Q used hints x = true := by
      simpa [hy] using List.all_eq_true.mp hw x hm
    obtain ⟨hl,h2,hp⟩ := ht
    have hz := reject_sound hl h2 hp
    exact Bool.noConfusion (hc.symm.trans hz)

theorem tracks_of_child_state {minTwo k P Q x lo' P' Q' : ℕ}
    {used hints used' hints' ys : List ℕ}
    (hn : childState P Q used hints x = (lo',P',Q',used',hints'))
    (hr : ChildTracks minTwo k P Q used hints x ys) :
    Tracks minTwo k lo' P' Q' used' hints' ys := by
  simp only [childState,Prod.mk.injEq] at hn
  rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact hr

end OMA.ComponentSearch
