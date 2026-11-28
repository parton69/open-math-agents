import Driver
import SearchInit

namespace OMA.ComponentSearch

def nextHints (hints : List ℕ) (x : ℕ) :=
  (x.minFac :: ((x+1).primeFactorsList ++ hints)).dedup

def reject (minTwo : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, P, Q, _, _ => P != Q
  | k+1, lo, P, Q, used, hints =>
    if Q = 0 ∨ ¬ Q.Coprime P then false
    else if P ≤ Q then true
    else
      let F := (hintRequired Q used hints).dedup
      if (F.any (· ∈ used)) || (k+1 < F.length) ||
          impossibleAt (k+1) lo P Q F minTwo then true
      else match nextValues minTwo (k+1) lo P Q F hints with
        | none => false
        | some opts => opts.all fun x =>
          if lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x) then
            let P0 := P*x
            let Q0 := Q*(x+1)
            let g := P0.gcd Q0
            reject minTwo k (x+1) (P0/g) (Q0/g) (used ++ [x.minFac]) (nextHints hints x)
          else true

theorem reject_sound {minTwo k lo P Q : ℕ} {used hints xs : List ℕ}
    (h : Tail k lo P Q used xs)
    (h2 : ∀ y ∈ xs, y.minFac = 2 → minTwo ≤ y)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints) :
    reject minTwo k lo P Q used hints = false := by
  induction k generalizing lo P Q used hints xs with
  | zero =>
    have he := List.length_eq_zero_iff.mp h.length_eq
    subst xs
    simpa [reject] using (by simpa using h.balance : Q = P).symm
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro he; have := h.length_eq; simp_all)
    unfold reject
    split
    · rfl
    next ht =>
      push Not at ht
      have hQ : 0 < Q := Nat.pos_of_ne_zero ht.1
      have hlt := below_target h hQ
      simp only [not_le.mpr hlt, ↓reduceIte]
      let F := (hintRequired Q used hints).dedup
      have hF : F.toFinset ⊆ bases (x::ys) := by
        intro p hm
        exact hintRequired_subset (hints := hints) h ht.2 ht.1 (by simpa [F] using hm)
      have hn : F.Nodup := List.nodup_dedup _
      have hcount := required_card_le hF
      rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
      have hdis : F.any (· ∈ used) = false := by
        apply List.any_eq_false.mpr
        intro p hp
        simpa using disjoint_old hF h.distinct p (List.mem_toFinset.mpr hp)
      have himp := impossibleAt_false_of_tail h ht.2 hF h.floor minTwo h2
      change (if F.any (· ∈ used) || decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F minTwo then _ else _) = false
      simp only [hdis, Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,
        ↓reduceIte]
      split
      next => rfl
      next values hv =>
        apply Bool.eq_false_iff.mpr
        intro hall
        have hx := nextValues_complete h hn hF ht.2 hQ hp h2 hv
        have hrec := List.all_eq_true.mp hall x hx
        have ⟨hpp,hlow,hbase⟩ := next_primepow h
        have hguard : lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x) :=
          ⟨hlow,hpp,hbase,h2 x List.mem_cons_self⟩
        simp only [if_pos hguard] at hrec
        let g := (P*x).gcd (Q*(x+1))
        have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hQ (by omega))
        have hhP : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hhQ : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hs := tail_step h hg hhP hhQ
        have hnxt (r : ℕ) (hr : r.Prime) (hd : r ∣ P*x / g) : r ∈ nextHints hints x := by
          have hdiv : r ∣ P*x := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
          rcases hr.dvd_mul.mp hdiv with hd | hd
          · simp [nextHints,hp r hr hd]
          · simp [nextHints,base_of_dvd_component hr hpp hd]
        have hr := ih hs (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) hnxt
        exact Bool.noConfusion (hr.symm.trans hrec)

end OMA.ComponentSearch
