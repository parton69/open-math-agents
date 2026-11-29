import EvenChoices

/-! A verified rejection computation for an odd suffix, supplied with verified prime hints. -/
namespace OMA.ComponentSearch

def evenReject (guess : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, P, Q, _, _ => P != Q
  | k+1, lo, P, Q, used, hints =>
    if earlyEven (k+1) P Q used.prod then true
    else
      let F := forcedHints Q hints
      if k+1 < F.length || impossibleAt (k+1) lo P Q F 0 then true
      else match evenChoices (guess (k+1) lo P Q) (k+1) lo P Q F used with
        | none => false
        | some opts => opts.all fun x =>
          if fastUsable 0 lo used x then
            let g := (P*x).gcd (Q*(x+1))
            evenReject guess k (x+1) (P*x/g) (Q*(x+1)/g)
              (used++[x.minFac]) ((x+1).primeFactorsList++hints)
          else true

theorem evenReject_sound {guess : ℕ → ℕ → ℕ → ℕ → ℕ} {k lo P Q : ℕ}
    {used hints xs : List ℕ} (h : Tail k lo P Q used xs) (hQ : 0<Q) (hc : Q.Coprime P)
    (h2 : 2 ∈ used) (hu : primeList used) (hh : primeList hints)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ used) :
    evenReject guess k lo P Q used hints = false := by
  induction k generalizing lo P Q used hints xs with
  | zero =>
    have hx := List.length_eq_zero_iff.mp h.length_eq
    subst xs
    simpa [evenReject] using (by simpa using h.balance : Q=P).symm
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro he; have := h.length_eq; simp_all)
    unfold evenReject
    rw [earlyEven_false h hc hQ hu h2]
    simp only [Bool.false_eq_true,reduceIte]
    let F := forcedHints Q hints
    have hF : F.toFinset ⊆ bases (x::ys) := forcedHints_subset h hc hh
    have hn : F.Nodup := List.nodup_dedup _
    have hpr : primeList F := by
      intro p hm
      exact hh p (List.mem_filter.mp (List.mem_dedup.mp hm)).1
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
    have himp := impossibleAt_false_of_tail h hc hF h.floor 0 (by simp)
    change (if decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F 0 then _ else _) = false
    simp only [Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,reduceIte]
    split
    next => rfl
    next values hv =>
      apply Bool.eq_false_iff.mpr
      intro hall
      have hx := evenChoices_complete h hn hpr hF hc hQ hp hv
      have hr := List.all_eq_true.mp hall x hx
      have ⟨hpp,hlow,hbase⟩ := next_primepow h
      have hgud : fastUsable 0 lo used x = true := by
        rw [fastUsable_eq hu]
        exact decide_eq_true ⟨hlow,hpp,hbase,by simp⟩
      simp only [hgud,reduceIte] at hr
      let g := (P*x).gcd (Q*(x+1))
      have hpos := Nat.mul_pos hQ (Nat.succ_pos x)
      have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hpos
      have hP' : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      have hQ' : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      have hnext := tail_step h hg hP' hQ'
      have hqpos : 0 < Q*(x+1)/g := Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hg
      have hcop := (Nat.coprime_div_gcd_div_gcd hg).symm
      have hused : primeList (used++[x.minFac]) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact hu p hm
        · simpa only [List.mem_singleton.mp hm] using (Nat.minFac_prime (ne_of_gt hpp.one_lt))
      have hhints : primeList ((x+1).primeFactorsList++hints) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact Nat.prime_of_mem_primeFactorsList hm
        · exact hh p hm
      have hpr' (p : ℕ) (hpr : p.Prime) (hd : p ∣ P*x/g) : p ∈ used++[x.minFac] := by
        have hdiv := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        rcases hpr.dvd_mul.mp hdiv with hd|hd
        · simp [hp p hpr hd]
        · simp [base_of_dvd_component hpr hpp hd]
      have hrec := ih hnext hqpos hcop (List.mem_append_left _ h2) hused hhints hpr'
      exact Bool.noConfusion (hrec.symm.trans hr)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.evenReject_sound
