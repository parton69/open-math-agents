import OptionalBudget
import CapacityCut

/-! Certified denominator and dyadic tests tightened by concentrating excess product. -/
namespace OMA.ComponentSearch
open Finset

def residualHint (Q : ℕ) (S : Finset ℕ) := Q / ∏p∈S,p^(padicValNat p Q)

def concentrationCut (k U P Q A : ℕ) (used F : List ℕ) : Bool :=
  let S:=F.toFinset
  let d:=k-S.card
  let R := residualHint Q S
  let V:=max (U^d) (if R∣Q ∧ R.Coprime (∏p∈S,p) then R else 0)
  let E:=padicValNat 2 P+(if 2∈used then 0 else A)-(padicValNat 2 Q+∑p∈S,baseCost p)
  let W:=max ((U+1)^d) (2^E)
  let w:=firstForcedPower U Q (2^A)
  let X:=(P*(∏p∈S,w p))*U^(d-1)
  let Y:=(Q*(∏p∈S,(w p+1)))*(U+1)^(d-1)
  decide (0<d) && (decide (Y*(V+U^(d-1)) < X*V) ||
    decide (Y*W+X*(U+1)^(d-1) < X*W))

theorem concentrationCut_false {k lo P Q A U : ℕ} {used L F : List ℕ}
    (h : Tail k lo P Q used L) (hp : P≠0) (hq : Q≠0) (hc : Q.Coprime P)
    (h2 : ∀x∈L,x.minFac=2 → 2^A≤x) (hs : F.toFinset ⊆ bases L)
    (hu : ∀x∈L,U≤x) : concentrationCut k U P Q A used F=false := by
  let S:=F.toFinset
  let O:=optional L S
  let d:=k-S.card
  let R:=residualHint Q S
  let E:=padicValNat 2 P+(if 2∈used then 0 else A)-(padicValNat 2 Q+∑p∈S,baseCost p)
  let w:=firstForcedPower U Q (2^A)
  have hl : O.length=d := (optional_length hs (List.nodup_append.mp h.distinct).2.1).trans
    (by rw [h.length_eq])
  have hf {x} (hx : x∈O) := hu x (List.mem_filter.mp hx).1
  have hV : max (U^d) (if R∣Q ∧ R.Coprime (∏p∈S,p) then R else 0) ≤ O.prod := by
    apply max_le
    · rw [←hl];exact pow_floor_le_prod O (fun _ => hf)
    · split
      next hr =>
        have hd := optional_dvd L hr.2 (hr.1.trans (hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _))) h.powers
        exact Nat.le_of_dvd (List.prod_pos fun x hx => (h.powers x (List.mem_filter.mp hx).1).one_lt.trans' (by decide)) hd
      next => exact Nat.zero_le _
  have hW : max ((U+1)^d) (2^E) ≤ (O.map (·+1)).prod := by
    apply max_le
    · rw [←hl,←List.length_map (f:=fun x : ℕ => x+1) (as:=O)]
      apply pow_floor_le_prod
      intro y hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact Nat.add_le_add_right (hf hx) _
    · exact h.optional_two_power hp hq h2 hs
  have ht : Tail k U P Q used L := {h with floor:=hu}
  have hm := ht.optional_balance S w hs (fun x hx _ => forcedWeight_le ht hc h2 hx rfl)
  apply Bool.eq_false_iff.mpr
  intro ho
  unfold concentrationCut at ho
  dsimp only at ho
  have ⟨hd,hn⟩ := Bool.and_eq_true_iff.mp ho
  have hd' : 0<d := of_decide_eq_true hd
  obtain ⟨x,xs,he⟩ := List.exists_cons_of_ne_nil (show O≠[] by intro e;rw [e] at hl;simp at hl;omega)
  change (P*∏p∈S,w p)*O.prod≤(Q*∏p∈S,(w p+1))*(O.map (·+1)).prod at hm
  have hlen : d-1=xs.length := by rw [←hl,he];simp
  have hfloor : ∀y∈x::xs,U≤y := fun y hy => hf (he ▸ hy)
  rw [he] at hm hV hW
  have ⟨hv,hw⟩ := compressed_bounds hfloor hm hV hW
  rw [←hlen] at hv hw
  rcases Bool.or_eq_true_iff.mp hn with hbad|hbad
  · exact (not_lt_of_ge hv) (of_decide_eq_true hbad)
  · exact (not_lt_of_ge hw) (of_decide_eq_true hbad)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.concentrationCut_false
