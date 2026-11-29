import SumCapacity
import SharpCut

/-! Abundancy with one additional large component forced by the two-adic valuation budget. -/
namespace OMA.ComponentSearch
open Finset

theorem forcedWeight_le {k lo P Q A p : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P)
    (h2 : ∀ y ∈ xs, y.minFac=2 → 2^A ≤ y) {x : ℕ} (hx : x∈xs) (hb : x.minFac=p) :
    firstForcedPower lo Q (2^A) p ≤ x := by
  obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff _).mp (h.powers x hx)
  have heq := hq.pow_minFac he.ne'
  rw [heq] at hb
  subst p
  have hd := h.lower_power hc hq (e:=padicValNat q Q) (.inl pow_padicValNat_dvd) hx heq
  apply Nat.pow_le_pow_right hq.pos
  apply max_le ((Nat.pow_le_pow_iff_right hq.one_lt).mp hd)
  apply Nat.clog_le_of_le_pow
  apply max_le (h.floor _ hx)
  by_cases hh : q=2
  · simpa [hh] using h2 _ hx (heq.trans hh)
  · simp [hh]

theorem anonymous_abundance {k lo P Q A W x : ℕ} {used xs : List ℕ} {S : Finset ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P)
    (h2 : ∀ y ∈ xs, y.minFac=2 → 2^A ≤ y) (hs : S ⊆ bases xs)
    (hx : x ∈ xs) (hout : x.minFac ∉ S) (hW : W ≤ x) :
    P * lo^(k-(S.card+1)) * (W * ∏ p∈S,firstForcedPower lo Q (2^A) p) ≤
      Q * (lo+1)^(k-(S.card+1)) * ((W+1) * ∏ p∈S,(firstForcedPower lo Q (2^A) p+1)) := by
  let w := fun p => if p=x.minFac then W else firstForcedPower lo Q (2^A) p
  have hb : x.minFac ∈ bases xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hi := h.forced_bound (insert x.minFac S) w (Finset.insert_subset hb hs) (by
    intro y hy hy'
    by_cases hh : y.minFac=x.minFac
    · have heq := List.inj_on_of_nodup_map (List.nodup_append.mp h.distinct).2.1 hy hx hh
      simpa [w,hh,heq] using hW
    · simpa [w,hh] using forcedWeight_le h hc h2 hy rfl)
  rw [card_insert_of_notMem hout,prod_insert hout,prod_insert hout] at hi
  have hprod : (∏ p∈S,w p) = ∏ p∈S,firstForcedPower lo Q (2^A) p := by
    apply prod_congr rfl
    intro p hp
    simp [w,show p≠x.minFac by intro hh; exact hout (hh ▸ hp)]
  have hsucc : (∏ p∈S,(w p+1)) = ∏ p∈S,(firstForcedPower lo Q (2^A) p+1) := by
    apply prod_congr rfl
    intro p hp
    simp [w,show p≠x.minFac by intro hh; exact hout (hh ▸ hp)]
  simpa only [hprod,hsucc,w,if_pos rfl] using hi

def capacityCut (k U P Q A : ℕ) (used F : List ℕ) : Bool :=
  let S := F.toFinset
  let input := padicValNat 2 P + (if 2∈used then 0 else A)
  let provided := padicValNat 2 Q + ∑ p∈S,baseCost p
  let d := k-S.card
  if d=0 then decide (provided < input)
  else
    let t := (input-provided+d-1)/d
    let W := max U (2^t-1)
    let w := firstForcedPower U Q (2^A)
    decide (provided + d*(t-1) < input) &&
      decide (Q*(U+1)^(k-(S.card+1))*((W+1)*∏ p∈S,(w p+1)) <
        P*U^(k-(S.card+1))*(W*∏ p∈S,w p))

theorem capacityCut_false {k lo P Q A U : ℕ} {used xs F : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P≠0) (hq : Q≠0) (hc : Q.Coprime P)
    (h2 : ∀ y ∈ xs, y.minFac=2 → 2^A ≤ y) (hs : F.toFinset ⊆ bases xs)
    (hu : ∀ y ∈ xs, U ≤ y) : capacityCut k U P Q A used F = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  let S := F.toFinset
  have h' : Tail k U P Q used xs := {h with floor:=hu}
  unfold capacityCut at hh
  dsimp only at hh
  split at hh
  next hz =>
    have hh' := of_decide_eq_true hh
    obtain ⟨x,hx,hout,_⟩ := exists_optional_capacity h hp hq h2 hs (t:=1) (by simpa using hh')
    have hm : x.minFac ∈ bases xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hc' := required_card_le (Finset.insert_subset hm hs)
    rw [card_insert_of_notMem hout,h.length_eq] at hc'
    omega
  next hz =>
    obtain ⟨hind,hlt⟩ := Bool.and_eq_true_iff.mp hh
    have hind' := of_decide_eq_true hind
    let input := padicValNat 2 P + (if 2∈used then 0 else A)
    let provided := padicValNat 2 Q + ∑ p∈S,baseCost p
    let d := k-S.card
    let t := (input-provided+d-1)/d
    have he : padicValNat 2 Q + ((k-S.card)*(t-1)+∑ p∈S,baseCost p) < input := by
      simpa only [input,provided,d,S,t,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hind'
    obtain ⟨x,hx,hout,hbig⟩ := exists_optional_capacity h hp hq h2 hs he
    have hw : max U (2^t-1) ≤ x := max_le (hu x hx) (by omega)
    have hab := anonymous_abundance h' hc h2 hs hx hout hw
    exact (not_lt_of_ge hab) (of_decide_eq_true hlt)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.capacityCut_false
