import UnitaryLayers

/-! A valuation budget for cyclotomic layers in arbitrary unitary perfect numbers. -/
namespace OMA.BinaryLayers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- An odd binary-source prime is a prime factor of the unitary perfect number. -/
theorem binary_prime_mem {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hq2 : q≠2) (hd : q∣2^(padicValNat 2 n)+1) : q∈n.primeFactors := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hb : q ∣ 1+2^n.factorization 2 := by simpa [Nat.factorization_def n Nat.prime_two,add_comm] using hd
  have hprod := hb.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) h2)
  rw [prod_eq_two_mul hn] at hprod
  exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp hprod).resolve_left
    (fun h=>hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)),hn.2.ne'⟩

/-- The 3-adic valuation bounds the number of eligible odd-exponent sources.
The set may include primes outside the binary source. -/
theorem source_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ q∈S, q∈n.primeFactors ∧ q%3=2) :
    S.card ≤ (S.filter fun q=>Even (n.factorization q)).card + n.factorization 3 := by
  classical
  let W := S.filter fun q => ¬Even (n.factorization q)
  let v := fun q : ℕ => (1+q^n.factorization q).factorization 3
  have cnt : W.card ≤ ∑ q ∈ n.primeFactors, v q := by
    calc W.card = ∑ _q ∈ W, 1 := by simp
         _ ≤ ∑ q ∈ W, v q := by
           apply sum_le_sum
           intro q hq
           obtain ⟨hm,he⟩:=mem_filter.mp hq
           obtain ⟨_,qc⟩:=hS q hm
           have ho : Odd (n.factorization q) := Nat.not_even_iff_odd.mp he
           obtain ⟨j,hj⟩:=ho
           have modq : q ^ n.factorization q % 3=2 := by
             rw [hj,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,Nat.pow_mod,qc]
             have hs : q^2%3=1 := by rw [Nat.pow_mod,qc]
             rw [hs];simp
           apply (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) (by positivity)).mp
           simpa only [pow_one] using (by omega : 3 ∣ 1+q^n.factorization q)
         _ ≤ ∑ q ∈ n.primeFactors, v q :=
           sum_le_sum_of_subset (fun q hq=>(hS q (mem_filter.mp hq).1).1)
  have allv : (∑ q ∈ n.primeFactors, v q) = n.factorization 3 := by
    dsimp [v]
    rw [← Nat.factorization_prod_apply (fun q _ => by positivity),prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  have split:=S.card_filter_add_card_filter_not (fun q=>Even (n.factorization q))
  change _ + W.card = _ at split
  omega

/-- Every unitary perfect number obeys this bound, with no condition on the
number of repeated primes or on the valuation at three. -/
theorem even_source_budget {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz2 : z≠2) (hz3 : z%3=2) (ha : Even (padicValNat 2 n)) (hd : z∣2^(padicValNat 2 n)+1) :
    (padicValNat 2 n).factorization z ≤
      (n.primeFactors.filter fun q=>z<q ∧ q%3=2 ∧ Even (n.factorization q)).card + n.factorization 3 := by
  classical
  let a:=padicValNat 2 n
  have a0 : a≠0 := fun e=>hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (by change z∣2^a+1 at hd; simpa [e] using hd))
  obtain ⟨S,hc,hs⟩:=binary_layers hz hz2 hz3 ha a0 hd (a.factorization z) (Nat.ordProj_dvd a z)
  have base (q : ℕ) (hm : q∈S) : q∈n.primeFactors := by
    obtain ⟨pr,_,lt,div⟩:=hs q hm
    exact binary_prime_mem hn pr (by have :=hz.two_le;omega) div
  have bound:=source_budget hn S (fun q hm=>⟨base q hm,(hs q hm).2.1⟩)
  have sub : (S.filter fun q=>Even (n.factorization q)) ⊆
      n.primeFactors.filter fun q=>z<q ∧ q%3=2 ∧ Even (n.factorization q) := by
    intro q h
    obtain ⟨hm,he⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨base q hm,(hs q hm).2.2.1,(hs q hm).2.1,he⟩
  exact hc ▸ bound.trans (Nat.add_le_add_right (card_le_card sub) _)

end OMA.BinaryLayers
#print axioms OMA.BinaryLayers.even_source_budget
