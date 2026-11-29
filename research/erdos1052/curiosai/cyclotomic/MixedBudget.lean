import Mixed

/-! Count all eligible exponent-prime layers together, including multiplicity,
and charge them to the actual support and 3-adic valuation of a unitary perfect number. -/
namespace OMA.BinaryLayers
open Finset

def eligible (a B z : ℕ) : Bool := decide (z≠2 ∧ z%3=2 ∧ B≤z ∧ z∣2^a+1)

private theorem filtered_dvd (f : ℕ→Bool) (l : List ℕ) : (l.filter f).prod ∣ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases e : f x=true
    · simpa [List.filter_cons,e] using (Nat.mul_dvd_mul_left x ih)
    · simpa [List.filter_cons,e] using ih.trans (dvd_mul_left l.prod x)

/-- A distinct large binary-source prime is forced by every occurrence, with
multiplicity, of an eligible prime in the dyadic exponent. -/
theorem mixed_binary_layers {a : ℕ} (ha : Even a) (ha0 : a≠0) (B : ℕ) :
    let l:=a.primeFactorsList.filter (eligible a B)
    ∃ S : Finset ℕ, S.card=l.length ∧ ∀q∈S,q.Prime ∧ q%3=2 ∧ B<q ∧ q∣2^a+1 := by
  intro l
  have mon : l.Pairwise (·≤·) := (Nat.primeFactorsList_sorted a).pairwise.filter _
  have typ (p : ℕ) (hm : p∈l) : p.Prime ∧ p≠2 ∧ p%3=2 ∧ B≤p ∧ p∣2^a+1 :=
    ⟨Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hm).1,of_decide_eq_true (List.mem_filter.mp hm).2⟩
  have hdiv : l.prod∣a := Nat.prod_primeFactorsList ha0 ▸ filtered_dvd _ _
  obtain ⟨b,hb⟩:=hdiv
  have ho : Odd l.prod := by
    have f (s : List ℕ) (h : ∀r∈s,Odd r) : Odd s.prod := by
      induction s with
      | nil => exact odd_one
      | cons v s ih => exact (h v (by simp)).mul (ih fun r hr=>h r (by simp [hr]))
    exact f l fun p hp=>(typ p hp).1.odd_of_ne_two (typ p hp).2.1
  have hb0 : b≠0 := fun e=>ha0 (by simp [hb,e])
  have be : Even b := by
    have hmod := congrArg (·%2) hb
    rw [Nat.mul_mod,Nat.odd_iff.mp ho] at hmod
    exact Nat.even_iff.mpr (by simpa [Nat.even_iff.mp ha] using hmod.symm)
  have h3 : 2^b%3=1 := by
    obtain ⟨j,hj⟩:=be
    rw [hj,←two_mul,pow_mul,Nat.pow_mod];norm_num
  have xy : (2^b)^l.prod=2^a := by rw [←pow_mul,hb,Nat.mul_comm b]
  obtain ⟨S,hc,hs⟩:=mixed_layers (B:=B) l mon ((by decide : Even 2).pow_of_ne_zero hb0) h3
    (fun p hp=>⟨(typ p hp).1,(typ p hp).2.1,(typ p hp).2.2.1,(typ p hp).2.2.2.1⟩)
    (fun p hp=>xy ▸ (typ p hp).2.2.2.2)
  exact ⟨S,hc,fun q hm=>⟨(hs q hm).1,(hs q hm).2.1,(hs q hm).2.2.1,xy ▸ (hs q hm).2.2.2.1⟩⟩

/-- The even-exponent exceptions and the available 3-adic valuation pay for
all counted factors of a simultaneously. Each small odd-exponent source already
uses at least one unit of this budget. -/
theorem mixed_even_source_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (padicValNat 2 n)) (B : ℕ) :
    let a:=padicValNat 2 n
    (a.primeFactorsList.filter (eligible a B)).length +
        (n.primeFactors.filter fun q=>q≤B ∧ q%3=2 ∧ ¬Even (n.factorization q)).card ≤
      (n.primeFactors.filter fun q=>B<q ∧ q%3=2 ∧ q∣2^a+1 ∧ Even (n.factorization q)).card + n.factorization 3 := by
  classical
  intro a
  have ha0 : a≠0 := by
    change padicValNat 2 n≠0
    rw [←Nat.factorization_def n Nat.prime_two]
    exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)).ne'
  obtain ⟨S,hc,hs⟩:=mixed_binary_layers ha ha0 B
  let T:=n.primeFactors.filter fun q=>q≤B ∧ q%3=2 ∧ ¬Even (n.factorization q)
  have mem (q : ℕ) (hm : q∈S) : q∈n.primeFactors := by
    obtain ⟨pr,_,_,div⟩:=hs q hm
    have oo : ¬2∣2^a+1 := by
      have h:=dvd_pow_self 2 ha0
      intro hd
      exact (by decide : ¬2∣1) ((Nat.dvd_add_left h).mp (by simpa [add_comm] using hd))
    have q2 : q≠2 := by rintro rfl; exact oo div
    exact binary_prime_mem hn pr q2 div
  have dj : Disjoint S T := Finset.disjoint_left.mpr fun q hS hT=>
    (not_lt_of_ge (mem_filter.mp hT).2.1) (hs q hS).2.2.1
  have hb:=source_budget hn (S∪T) (by
    intro q hq
    rcases mem_union.mp hq with hm|hm
    · exact ⟨mem q hm,(hs q hm).2.1⟩
    · exact ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.2.1⟩)
  rw [card_union_of_disjoint dj,hc] at hb
  apply hb.trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro q hq
  obtain ⟨hm,he⟩:=mem_filter.mp hq
  rcases mem_union.mp hm with hm|hm
  · exact mem_filter.mpr ⟨mem q hm,(hs q hm).2.2.1,(hs q hm).2.1,(hs q hm).2.2.2,he⟩
  · exact False.elim ((mem_filter.mp hm).2.2.2 he)

end OMA.BinaryLayers
#print axioms OMA.BinaryLayers.mixed_binary_layers
#print axioms OMA.BinaryLayers.mixed_even_source_budget
