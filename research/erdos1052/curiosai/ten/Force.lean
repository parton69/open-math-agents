import Mathlib

/-! Necessary conditions for completions of a unitary-perfect component prefix. -/
namespace OMA.ComponentSearch

open Finset

/-- P/Q is the reduced quotient of the missing abundancy. -/
def Completes (P Q : ℕ) (L : List ℕ) : Prop := P * L.prod = Q * (L.map (·+1)).prod

def bases (L : List ℕ) : Finset ℕ := (L.map Nat.minFac).toFinset

def required (Q : ℕ) (needsTwo : Bool) : Finset ℕ :=
  if needsTwo then insert 2 Q.primeFactors else Q.primeFactors

theorem base_of_dvd_component {p x : ℕ} (hp : p.Prime) (hx : IsPrimePow x) (hd : p ∣ x) :
    x.minFac = p := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hx
  rw [hq.pow_minFac hk.ne']
  exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm

theorem base_of_dvd_prod {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hx : ∀ x ∈ L, IsPrimePow x) (hd : p ∣ L.prod) : p ∈ bases L := by
  induction L with
  | nil => simp [hp.not_dvd_one] at hd
  | cons x L ih =>
    rcases hp.dvd_mul.mp hd with hd | hd
    · simp [bases,base_of_dvd_component hp (hx _ (by simp)) hd]
    · have := ih (fun y hy => hx _ (by simp [hy])) hd
      simpa [bases] using Or.inr (a := p = x.minFac) this

theorem required_subset {P Q : ℕ} {L : List ℕ} {needsTwo : Bool}
    (hc : Q.Coprime P) (h : Completes P Q L) (hL : ∀ x ∈ L, IsPrimePow x)
    (h2 : needsTwo = true → 2 ∈ bases L) : required Q needsTwo ⊆ bases L := by
  have hd : Q ∣ L.prod := hc.dvd_of_dvd_mul_left (h ▸ dvd_mul_right Q _)
  have hs : Q.primeFactors ⊆ bases L := fun p hp =>
    base_of_dvd_prod (Nat.prime_of_mem_primeFactors hp) hL ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  cases needsTwo
  · exact hs
  · exact insert_subset (h2 rfl) hs

theorem required_card_le {F : Finset ℕ} {L : List ℕ} (h : F ⊆ bases L) : F.card ≤ L.length := by
  exact (card_le_card h).trans (by simpa [bases] using (L.map Nat.minFac).toFinset_card_le)

theorem forced_of_full {F : Finset ℕ} {L : List ℕ} {x : ℕ}
    (hF : F ⊆ bases (x::L)) (hcard : (x::L).length ≤ F.card) : x.minFac ∈ F := by
  have hEq : F = bases (x::L) := eq_of_subset_of_card_le hF (by
    apply le_trans _ hcard
    simpa [bases] using ((x::L).map Nat.minFac).toFinset_card_le)
  simp [hEq,bases]

theorem disjoint_old {F : Finset ℕ} {used L : List ℕ}
    (hF : F ⊆ bases L) (hn : (used ++ L.map Nat.minFac).Nodup) :
    ∀ p ∈ F, p ∉ used := by
  intro p hp hu
  exact List.disjoint_of_nodup_append hn hu (List.mem_toFinset.mp (hF hp))

theorem forced_or_smooth {P Q x : ℕ} {L : List ℕ} {F : Finset ℕ}
    (h : Completes P Q (x::L)) (hp : ∀ y ∈ L, IsPrimePow y) (hP : P ≠ 0)
    (hF : F ⊆ bases (x::L)) (ht : L.length ≤ F.card) :
    x.minFac ∈ F ∨ (∀ r, r.Prime → r ∣ x+1 → r ∈ P.primeFactors ∪ F) ∧
      (∀ r, r.Prime → r ∉ F → ∀ e : ℕ, r ^ e ∣ x+1 → r ^ e ∣ P) := by
  by_cases hx : x.minFac ∈ F
  · exact Or.inl hx
  right
  have sub : F ⊆ bases L := by
    intro q hq
    have := hF hq
    simp only [bases,List.map_cons,List.toFinset_cons,mem_insert] at this
    exact this.resolve_left (fun e => hx (e ▸ hq))
  have heq : F = bases L := eq_of_subset_of_card_le sub (by
    apply le_trans _ ht
    simpa [bases] using (L.map Nat.minFac).toFinset_card_le)
  have hprod : x+1 ∣ x * (P*L.prod) := by
    calc x+1 ∣ Q * ((x+1) * (L.map (·+1)).prod) := dvd_mul_of_dvd_right (dvd_mul_right _ _) Q
         _ = x * (P*L.prod) := by simpa [Completes,mul_left_comm] using h.symm
  have htail := (show (x+1).Coprime x by simp).dvd_of_dvd_mul_left hprod
  constructor
  · intro r hr hd
    rcases hr.dvd_mul.mp (hd.trans htail) with hP' | hL'
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hr,hP',hP⟩)
    · exact mem_union_right _ (heq ▸ base_of_dvd_prod hr hp hL')
  · intro r hr hnot e hd
    have hnd : ¬ r ∣ L.prod := fun he => hnot (heq ▸ base_of_dvd_prod hr hp he)
    exact ((hr.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_right (hd.trans htail)

end OMA.ComponentSearch

#print axioms OMA.ComponentSearch.forced_or_smooth
