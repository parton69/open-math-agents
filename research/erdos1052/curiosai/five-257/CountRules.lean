import Step
import Sources

/-! Cardinality and terminal constraints on a partially specified finite successor forest. -/
namespace OMA.UnitaryForest

def openTops (X : List ℕ) := (opens X).filter (fun p => p%16=1)

theorem card_tail {P : Finset ℕ} {X : List ℕ} {z N k : ℕ} (C : Ctx P z)
    (S : St P X N) (hk : P.card ≤ k) (hN : 1 ≤ N) :
    ∏ p ∈ P.filter (fun p => p∉X), weight p ≤ weight N ^ (k-X.length) := by
  let Q := P.filter (fun p => p∉X)
  have hx : X.toFinset ⊆ P := fun _ h => S.subset _ (List.mem_toFinset.mp h)
  have hq : Q = P \ X.toFinset := by ext; simp [Q]
  have hc : Q.card ≤ k-X.length := by
    rw [hq,Finset.card_sdiff_of_subset hx, List.toFinset_card_of_nodup S.nd]
    omega
  have wN : 1 ≤ weight N := by unfold weight; exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ wN hc)
  change (∏ p ∈ Q, weight p) ≤ _
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => by unfold weight; positivity) ?_
  intro p hp
  have hge : N ≤ p := by
    by_contra! h
    exact (Finset.mem_filter.mp hp).2 (S.complete _ (Finset.mem_filter.mp hp).1 h)
  have pos : (0:ℚ) < N := by exact_mod_cast hN
  unfold weight
  gcongr

theorem terminal_count {P : Finset ℕ} {X : List ℕ} {N k : ℕ}
    (S : St P X N) (T : Terminals P) (hk : P.card≤k) :
    2 ≤ k-X.length + (openTops X).length := by
  obtain ⟨p,hp,q,hq,hne,hp16,hq16,hpd,hqd⟩ := T.exists_pair
  let Q := P \ X.toFinset
  have hx : X.toFinset ⊆ P := fun _ h => S.subset _ (List.mem_toFinset.mp h)
  have hc : Q.card ≤ k-X.length := by
    dsimp only [Q]
    rw [Finset.card_sdiff_of_subset hx,List.toFinset_card_of_nodup S.nd]
    omega
  have member (r : ℕ) (hr : r∈P) (h16 : r%16=1) (hn : ∀ s∈P, ¬r∣s+1) :
      r∈Q ∪ (openTops X).toFinset := by
    by_cases hm : r∈X
    · apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨hm, List.all_eq_true.mpr ?_⟩, by simp [h16]⟩
      intro s hs
      simp only [bne_iff_ne]
      exact fun h => hn s (S.subset _ hs) (Nat.dvd_of_mod_eq_zero h)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr,fun h => hm (List.mem_toFinset.mp h)⟩)
  have sub : ({p,q}:Finset ℕ) ⊆ Q∪(openTops X).toFinset :=
    Finset.insert_subset (member p hp hp16 hpd) (Finset.singleton_subset_iff.mpr (member q hq hq16 hqd))
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_pair hne] at h
  exact h.trans (Nat.add_le_add hc (List.toFinset_card_le _))

def countLow (k : ℕ) (K : ℚ) (X : List ℕ) (N : ℕ) : Bool :=
  decide (1≤N ∧ K*score X*weight N^(k-X.length)<2)

theorem count_low {P : Finset ℕ} {X : List ℕ} {z N k : ℕ} (C : Ctx P z)
    (S : St P X N) (hk : P.card≤k) {K : ℚ} (hK : 0≤K) (lo : 2≤K*∏ p∈P,weight p)
    (h : countLow k K X N=true) : False := by
  obtain ⟨hN,hlt⟩ := of_decide_eq_true h
  rw [split_score S,← mul_assoc] at lo
  have hx : 0 ≤ score X := by
    apply List.prod_nonneg
    intro p hp
    obtain ⟨u,-,rfl⟩ := List.mem_map.mp hp
    unfold weight
    positivity
  exact (not_lt_of_ge (lo.trans (mul_le_mul_of_nonneg_left (card_tail C S hk hN) (mul_nonneg hK hx)))) hlt

end OMA.UnitaryForest
