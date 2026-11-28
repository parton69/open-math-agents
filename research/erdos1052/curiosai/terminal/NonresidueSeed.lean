import BaseForest

/-! Select a terminal whose residue cannot be an eighth root of unity modulo 257. -/
namespace OMA.UnitaryForest

private theorem prod_eighth {L : List ℕ} (h : ∀q∈L, (q : ZMod 257)^8=1) :
    (L.prod : ZMod 257)^8=1 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.prod_cons,Nat.cast_mul,mul_pow,h q (by simp),one_mul]
    exact ih (fun p hp => h p (List.mem_cons_of_mem q hp))

theorem base_nonroot (k : ℕ) (hk : 0 < k) : ∃ q : ℕ, q.Prime ∧ q≠2 ∧
    q ∣ 1+257^k ∧ (q : ZMod 257)^8≠1 := by
  let m:=(1+257^k)/2
  have hodd : Odd (257^k : ℕ) := (show Odd (257:ℕ) by decide).pow
  obtain ⟨b,hb⟩ := hodd
  have He : 2*m=1+257^k := by dsimp [m]; omega
  have H0 : 0 < m := by omega
  have h4 : (257^k : ℕ)%4=1 := by rw [Nat.pow_mod]; norm_num
  have ho : ¬2∣m := by omega
  have ht : (2 : ZMod 257)*(m : ZMod 257)=1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod 257)) He
    push_cast at he
    have hz : (257 : ZMod 257)=0 := by decide
    simpa only [hz,zero_pow hk.ne',add_zero] using he
  have H : ∃ q ∈ m.primeFactorsList, (q : ZMod 257)^8≠1 := by
    by_contra! hg
    have hprod := prod_eighth hg
    rw [Nat.prod_primeFactorsList H0.ne'] at hprod
    have hh := congrArg (fun z : ZMod 257 => z^8) ht
    simp only [mul_pow,hprod,one_pow,mul_one] at hh
    exact (by decide : (2 : ZMod 257)^8 ≠ 1) hh
  obtain ⟨q,hq,hn⟩ := H
  have hd := Nat.dvd_of_mem_primeFactorsList hq
  refine ⟨q,Nat.prime_of_mem_primeFactorsList hq,fun hz => ho (hz ▸ hd),?_,hn⟩
  rw [←He]
  exact hd.trans (dvd_mul_left m 2)

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.base_nonroot

namespace OMA.UnitaryForest

theorem selected_clean_block {n t v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=2^(9+t)*v) (hv : Odd v)
    (h5 : 5∈simple n 257) (h19 : 19∈simple n 257) :
    ∃ q m, BaseBlock n q ∧ (q : ZMod 257)^8 ≠ 1 ∧ q+1=2*m ∧ 1 < m ∧
      2^(9+t)∣m-1 ∧ Squarefree m ∧
      (∀ p∈m.primeFactors,p∈simple n 257 ∧ p≠3 ∧ p≠5 ∧ p%3=1) := by
  obtain ⟨q,hq,hq2,hd,hnon⟩ := base_nonroot (2^(9+t)) (by positivity)
  have hb := base_block hn hs he hv h5 h19 hq hq2 hd
  obtain ⟨j,m,heq,hm,h512,hthree,hsq,hpr⟩ := hb.children
  have hno : ¬257∣q+1 := by
    intro hz
    have hcast := (ZMod.natCast_eq_zero_iff (q+1) 257).mpr hz
    push_cast at hcast
    have hneg : (q : ZMod 257)= -1 := eq_neg_of_add_eq_zero_left hcast
    apply hnon
    rw [hneg]
    decide
  have hj : j=0 := by
    by_contra hz
    apply hno
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 257 hz) 2) m
  subst j
  simp only [pow_zero,mul_one] at heq
  have hdy := dyadic_seed (t:=9+t) hq hq2 (dvd_refl _) (by simpa [add_comm] using hd)
  have he' : q-1 = 2*(m-1) := by omega
  rw [he',pow_succ] at hdy
  have hdiv : 2^(9+t)∣m-1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa [Nat.mul_comm] using hdy)
  exact ⟨q,m,hb,hnon,heq,hm,hdiv,hsq,hpr⟩

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.selected_clean_block
