import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! Primitive primes in the residue class 2 modulo 3 from prime powers dividing an odd exponent. -/
namespace OMA.PrimitiveForcing

theorem minus_two_order {p j q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : q ∣ 1 + 2 ^ p ^ (j+1)) (hprev : ¬ q ∣ 1 + 2 ^ p ^ j) :
    orderOf (-2 : ZMod q) = p ^ (j+1) := by
  have link (k : ℕ) : (-2 : ZMod q) ^ p ^ k = 1 ↔ q ∣ 1 + 2 ^ p ^ k := by
    rw [(hodd.pow).neg_pow, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  obtain ⟨i, hi, horder⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one ((link (j+1)).mpr hq))
  by_cases hij : i ≤ j
  · exact False.elim (hprev ((link j).mp (orderOf_dvd_iff_pow_eq_one.mp
      (horder ▸ pow_dvd_pow p hij))))
  · rwa [show i = j+1 by omega] at horder

theorem primitive_of_prime_power
    (quotient : ∀ z e : ℕ, Odd e → ∃ Q : ℕ, 1 + z ^ e = (z+1)*Q ∧ Q % (z+1) = e % (z+1))
    (factor : ∀ N : ℕ, N % 3 = 2 → ∃ q, q.Prime ∧ q ∣ N ∧ q % 3 = 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (j : ℕ) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ q ∣ 1 + 2 ^ p ^ (j+1) ∧
      orderOf (-2 : ZMod q) = p ^ (j+1) := by
  have hodd := hp.eq_two_or_odd'.resolve_left hp2
  let x := 2 ^ p ^ j
  have h3x : 3 ∣ x+1 := by
    have hz := (hodd.pow (n := j)).nat_add_dvd_pow_add_pow 2 1
    simpa [x] using hz
  obtain ⟨Q, hQ, hcong⟩ := quotient x p hodd
  have hQ3 : Q % 3 = 2 := by
    calc Q % 3 = p % 3 := (show Q ≡ p [MOD x+1] from hcong).of_dvd h3x
         _ = 2 := hp3
  obtain ⟨q, hq, hqQ, hq3⟩ := factor Q hQ3
  have hdiv : q ∣ 1 + 2 ^ p ^ (j+1) := by
    rw [pow_succ p, pow_mul]
    exact hQ ▸ dvd_mul_of_dvd_right hqQ _
  refine ⟨q, hq, hq3, hdiv, minus_two_order hp hodd hdiv ?_⟩
  intro hd
  have hqx : q ∣ x+1 := by simpa [x, add_comm] using hd
  have hqp : q ∣ p := Nat.modEq_zero_iff_dvd.mp (((show Q ≡ p [MOD x+1] from hcong).of_dvd hqx).symm.trans (Nat.modEq_zero_iff_dvd.mpr hqQ))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  have : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  rw [ZMod.pow_card_pow] at hz
  have hqthree : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by convert hz using 1; norm_num)
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqthree
  omega

open Finset

theorem count_forced {a : ℕ} (ha : a ≠ 0) (T : Finset ℕ)
    (hf : ∀ p ∈ a.primeFactors, p % 3 = 2 → ∀ j : ℕ, p ^ (j+1) ∣ a →
      ∃ q ∈ T, orderOf (-2 : ZMod q) = p ^ (j+1)) :
    ∑ p ∈ a.primeFactors.filter (fun p => p % 3 = 2), a.factorization p ≤ T.card := by
  classical
  let P := a.primeFactors.filter (fun p => p % 3 = 2)
  let D := P.sigma fun p => range (a.factorization p)
  have spec (i : D) : ∃ q ∈ T, orderOf (-2 : ZMod q) = i.val.1 ^ (i.val.2+1) := by
    obtain ⟨hp, hj⟩ := mem_sigma.mp i.property
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    exact hf _ hp hc _ ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization ha |>.mpr (mem_range.mp hj))
  choose f hfT horder using spec
  have hinj : Function.Injective (fun i : D => (⟨f i, hfT i⟩ : T)) := by
    rintro ⟨⟨p,i⟩,hi⟩ ⟨⟨r,j⟩,hj⟩ he
    have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hi).1).1
    have hr := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hj).1).1
    have h := congrArg (fun q : T => orderOf (-2 : ZMod q.val)) he
    dsimp only at h
    rw [horder, horder] at h
    obtain ⟨rfl, rfl⟩ := hp.pow_inj hr h
    rfl
  simpa [D,P,Finset.card_sigma] using card_le_card_of_injective hinj

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3 two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd fact2_eq fact_pos dvd_two_mul_of_src cop2)

theorem primitive_in_n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2 = 1) {p j : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hd : p ^ (j+1) ∣ padicValNat 2 n) :
    ∃ q ∈ n.primeFactors.erase 2, q % 3 = 2 ∧
      q ∣ 1 + 2 ^ p ^ (j+1) ∧ orderOf (-2 : ZMod q) = p ^ (j+1) := by
  have hn := h.2.ne'
  obtain ⟨k,hk⟩ := hd
  have hok : Odd k := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ha)).2
  have hop : Odd (p ^ (j+1)) := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ha)).1
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [pow_succ] at hop
    exact (by decide : ¬ Odd 2) (Nat.odd_mul.mp hop).2
  obtain ⟨q,hq,hq3,hqd,ho⟩ := primitive_of_prime_power (fun _ _ => exists_quot_mod)
    exists_prime_mod3 hp hp2 hp3 j
  have hdiv : q ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq, hk, pow_mul]
    apply hqd.trans
    simpa only [one_pow, add_comm] using hok.nat_add_dvd_pow_add_pow (2 ^ p ^ (j+1)) 1
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_left (dvd_pow_self 2 (pow_ne_zero _ hp.ne_zero))).mp hqd
    omega
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hqn := (cop2 hq hq2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h h2 hdiv)
  have hqm := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩
  exact ⟨q,mem_erase.mpr ⟨hq2,hqm⟩,hq3,hqd,ho⟩

theorem primitive_class {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2)
    (hd : Odd d) (ho : orderOf (-2 : ZMod q) = d) : q % 24 = 11 ∨ q % 24 = 17 := by
  have : Fact q.Prime := ⟨hq⟩
  have hs : IsSquare (-2 : ZMod q) := by
    obtain ⟨k,hk⟩ := hd
    have he := pow_orderOf_eq_one (-2 : ZMod q)
    rw [ho,hk] at he
    refine ⟨(-2 : ZMod q) ^ (k+1), ?_⟩
    rw [← pow_add, show k+1+(k+1) = (2*k+1)+1 by omega, pow_succ, he, one_mul]
  have := (ZMod.exists_sq_eq_neg_two_iff hq2).mp hs
  omega

/-- Every odd-exponent witness costs at least one additional factor of three. -/
theorem odd_source_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2 = 1) :
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).filter (fun q => q % 24 = 11 ∨ q % 24 = 17)
    (∑ p ∈ a.primeFactors.filter (fun p => p % 3 = 2), a.factorization p) + 1 + a.factorization 3 ≤
      (T.filter fun q => n.factorization q % 2 = 0).card + n.factorization 3 := by
  classical
  intro a T
  have hcount : (∑ p ∈ a.primeFactors.filter (fun p => p % 3 = 2), a.factorization p) ≤ T.card := by
    apply count_forced (by dsimp [a]; omega)
    intro p hp hp3 j hd
    obtain ⟨q,hq,hq3,_,ho⟩ := primitive_in_n h ha (Nat.prime_of_mem_primeFactors hp) hp3 hd
    have hodd : Odd (p ^ (j+1)) := by
      obtain ⟨k,hk⟩ := hd
      exact (Nat.odd_mul.mp (hk ▸ (show Odd a from Nat.odd_iff.mpr ha))).1
    have hm := mem_erase.mp hq
    have hc := primitive_class (Nat.prime_of_mem_primeFactors hm.2) hm.1 hq3 hodd ho
    exact ⟨q,mem_filter.mpr ⟨hq,hc⟩,ho⟩
  let W := T.filter fun q => ¬ n.factorization q % 2 = 0
  let v := fun q : ℕ => (1 + q ^ n.factorization q).factorization 3
  have hW : W.card ≤ ∑ q ∈ n.primeFactors.erase 2, v q := by
    calc
      W.card = ∑ _q ∈ W, 1 := by simp
      _ ≤ ∑ q ∈ W, v q := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hqT,hnodd⟩ := mem_filter.mp hq
        have hc : q % 24 = 11 ∨ q % 24 = 17 := (mem_filter.mp hqT).2
        have hq3 : q % 3 = 2 := by omega
        have hcong := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_odd hq3
          (e := n.factorization q) (by omega)
        apply (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) (by positivity)).mp
        simpa only [pow_one] using (by omega : 3 ∣ 1 + q ^ n.factorization q)
      _ ≤ ∑ q ∈ n.primeFactors.erase 2, v q :=
        sum_le_sum_of_subset (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1)
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have hv : (∑ q ∈ n.primeFactors.erase 2, v q) + v 2 = n.factorization 3 := by
    rw [sum_erase_add _ _ htwo]
    dsimp [v]
    rw [← Nat.factorization_prod_apply (fun q _ => by positivity),
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h,
      Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  have hv2 : v 2 = 1 + a.factorization 3 := by
    dsimp [v,a]
    rw [fact2_eq, Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three]
    have hL := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide)
      (by decide) (by decide) (Nat.odd_iff.mpr ha)
    simpa [add_comm, padicValNat.self] using hL
  have hsplit := T.card_filter_add_card_filter_not (fun q => n.factorization q % 2 = 0)
  change _ + W.card = _ at hsplit
  omega

end OMA.PrimitiveForcing

#print axioms OMA.PrimitiveForcing.odd_source_budget
