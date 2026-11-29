import TwoCapacity
import BudgetForce

/-! A fixed number of optional odd bases must supply the outstanding two-adic valuation. -/
namespace OMA.ComponentSearch
open Finset

def succCost (x : ℕ) := padicValNat 2 (x+1)
def baseCost (p : ℕ) := if p = 2 then 0 else succCost p

theorem succCost_le_baseCost {x : ℕ} (hx : IsPrimePow x) : succCost x ≤ baseCost x.minFac := by
  by_cases h : x.minFac = 2
  · have hd := (Nat.minFac_eq_two_iff x).mp h
    have hodd : ¬ 2 ∣ x+1 := by omega
    simp [succCost,baseCost,h,padicValNat.eq_zero_of_not_dvd hodd]
  · simpa [succCost,baseCost,h] using primepower_successor_capacity hx h

theorem sum_succCosts (xs : List ℕ) :
    padicValNat 2 (xs.map (·+1)).prod = (xs.map succCost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hpos : 0 < (xs.map (·+1)).prod := List.prod_pos (by
      intro y hy; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy; omega)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,padicValNat.mul (by omega : x+1≠0) hpos.ne',ih,succCost]

theorem sum_budget_upper {xs : List ℕ} {F : Finset ℕ} {t : ℕ}
    (hp : ∀ x ∈ xs, IsPrimePow x) (hn : (xs.map Nat.minFac).Nodup)
    (hs : F ⊆ bases xs) (hb : ∀ x ∈ xs, x.minFac ∉ F → succCost x ≤ t) :
    (xs.map succCost).sum ≤ (xs.length-F.card)*t + ∑ p∈F,baseCost p := by
  induction xs generalizing F with
  | nil =>
    have hh : F=∅ := by simpa [bases] using hs
    simp [hh]
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have hsub : F.erase x.minFac ⊆ bases xs := by
      intro p hh
      obtain ⟨hneq,hF⟩ := mem_erase.mp hh
      simpa [bases,hneq] using hs hF
    have ih' := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) hn'.2 hsub (by
      intro y hy hnot
      apply hb y (List.mem_cons_of_mem _ hy)
      intro hm
      apply hnot
      apply mem_erase.mpr
      exact ⟨fun he => hn'.1 (List.mem_map.mpr ⟨y,hy,he⟩),hm⟩)
    by_cases hm : x.minFac ∈ F
    · have hc : (x::xs).length-F.card = xs.length-(F.erase x.minFac).card := by
        have := card_erase_add_one hm
        simp only [List.length_cons]; omega
      have hh := succCost_le_baseCost (hp x List.mem_cons_self)
      simpa only [hc,←sum_erase_add _ _ hm,List.map_cons,List.sum_cons,Nat.add_assoc] using
        show succCost x + (xs.map succCost).sum ≤ ((xs.length-(F.erase x.minFac).card)*t +
          (∑ p∈F.erase x.minFac,baseCost p)) + baseCost x.minFac by omega
    · rw [erase_eq_of_notMem hm] at ih' hsub
      have hc : (x::xs).length-F.card = xs.length-F.card+1 := by
        have := required_card_le hsub
        simp only [List.length_cons]; omega
      have hh := hb x List.mem_cons_self hm
      simp only [List.map_cons,List.sum_cons,hc,Nat.add_mul,one_mul]
      omega

theorem tail_even_input {k lo P Q A : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hlow : ∀ x ∈ xs, x.minFac=2 → 2^A ≤ x) :
    padicValNat 2 P + (if 2∈used then 0 else A) ≤ padicValNat 2 Q + (xs.map succCost).sum := by
  have he := tail_budget_valuation h hp hq
  rw [sum_succCosts] at he
  rw [he]
  apply Nat.add_le_add_left
  split
  next => omega
  next hnot =>
    obtain ⟨x,hx,hb⟩ := List.mem_map.mp ((List.mem_append.mp h.two).resolve_left hnot)
    obtain ⟨p,e,hp',he',rfl⟩ := (isPrimePow_nat_iff x).mp (h.powers x hx)
    have hx2 := hlow _ hx hb
    rw [hp'.pow_minFac he'.ne'] at hb
    subst p
    have hAe := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hx2
    have hd := (pow_dvd_pow (2:ℕ) hAe).trans (List.dvd_prod hx)
    have hxs : 0 < xs.prod := List.prod_pos (fun y hy => (h.powers y hy).one_lt.trans' (by decide))
    exact (padicValNat_dvd_iff_le hxs.ne').mp hd

theorem exists_optional_capacity {k lo P Q A t : ℕ} {used xs : List ℕ} {F : Finset ℕ}
    (h : Tail k lo P Q used xs) (hp : P≠0) (hq : Q≠0)
    (hu : ∀ x ∈ xs, x.minFac=2 → 2^A ≤ x) (hs : F ⊆ bases xs)
    (hind : padicValNat 2 Q + ((k-F.card)*(t-1) + ∑ p∈F,baseCost p) <
      padicValNat 2 P + (if 2∈used then 0 else A)) :
    ∃ x ∈ xs, x.minFac ∉ F ∧ 2^t ≤ x+1 := by
  by_contra! hall
  have he := tail_even_input h hp hq hu
  have hb := sum_budget_upper h.powers (List.nodup_append.mp h.distinct).2.1 hs (t:=t-1) (by
    intro x hx hF
    have hl := hall x hx hF
    have hn := Nat.le_of_dvd (Nat.succ_pos x) (pow_padicValNat_dvd (p:=2) (n:=x+1))
    by_contra! hbig
    have := Nat.pow_le_pow_right (by decide : 0<2) (show t ≤ succCost x by omega)
    change _ ≤ 2^(padicValNat 2 (x+1)) at this
    omega)
  rw [h.length_eq] at hb
  omega

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.exists_optional_capacity
