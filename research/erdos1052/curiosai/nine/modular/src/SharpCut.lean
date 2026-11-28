import BudgetForce

/-! Exact rational upper bounds for the abundancy of a residual list. -/

namespace OMA.ComponentSearch

/-- Smallest prime power at least U and divisible by the entire p-part of Q.
For p=2 the search can also supply a known lower bound on the two-component. -/
def firstForcedPower (U Q minTwo p : ℕ) :=
  p ^ max (padicValNat p Q) (Nat.clog p (max U (if p = 2 then minTwo else 0)))

/-- Returns true if a suffix with all its values ≥ U has too little abundancy.
F lists the mandatory prime bases; repeats in F are ignored. -/
def impossibleAt (k U P Q : ℕ) (F : List ℕ) (minTwo : ℕ := 0) : Bool :=
  let S := F.toFinset
  let w := firstForcedPower U Q minTwo
  decide (Q * (U+1)^(k-S.card) * (∏ p ∈ S, (w p+1)) <
    P * U^(k-S.card) * (∏ p ∈ S, w p))

theorem impossibleAt_false_of_tail {k lo P Q U : ℕ} {used L F : List ℕ}
    (h : Tail k lo P Q used L) (hc : Q.Coprime P) (hF : F.toFinset ⊆ bases L)
    (hu : ∀ x ∈ L, U ≤ x) (minTwo : ℕ)
    (h2 : ∀ x ∈ L, x.minFac = 2 → minTwo ≤ x) :
    impossibleAt k U P Q F minTwo = false := by
  let h' : Tail k U P Q used L := { h with floor := hu }
  have hw (x : ℕ) (hx : x ∈ L) (_ : x.minFac ∈ F.toFinset) :
      firstForcedPower U Q minTwo x.minFac ≤ x := by
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff x).mp (h.powers x hx)
    have hbase := hp.pow_minFac he.ne'
    have hdiv := h'.lower_power hc hp (e := padicValNat p Q) (.inl pow_padicValNat_dvd) hx hbase
    rw [hbase,firstForcedPower]
    apply Nat.pow_le_pow_right hp.pos
    apply max_le
    · exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hdiv
    · apply Nat.clog_le_of_le_pow
      apply max_le (hu _ hx)
      by_cases htwo : p = 2
      · simpa only [if_pos htwo] using h2 _ hx (hbase.trans htwo)
      · simp [htwo]
  have H := h'.forced_bound F.toFinset (firstForcedPower U Q minTwo) hF hw
  simpa only [impossibleAt, decide_eq_false_iff_not, not_lt] using H

theorem impossibleAt_cutoff {k lo P Q U x : ℕ} {used xs F : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hc : Q.Coprime P)
    (hF : F.toFinset ⊆ bases (x::xs)) (hcut : impossibleAt k U P Q F = true) : x < U := by
  by_contra! hh
  have hu : ∀ y ∈ x::xs, U ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact hh
    · exact hh.trans ((List.pairwise_cons.mp h.ordered).1 _ hm).le
  have H := impossibleAt_false_of_tail h hc hF hu 0 (by simp)
  simp [hcut] at H

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.impossibleAt_cutoff
