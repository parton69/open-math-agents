import ColorSetup

/-! Reconstruct a unitary-perfect integer from the disjoint source equations
in the normalized endpoint of RGerhardt-Pressmind's source-allocation reduction. -/
namespace OMA.UnitaryForest.Base10
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

private theorem product_order {P : Finset ℕ} (hp : ∀p∈P,p.Prime) (q : ℕ) :
    (∏p∈P,p).factorization q=if q∈P then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun x hx => (hp x hx).ne_zero)]
  calc
    _ = ∑ p∈P, (if p=q then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p h
      simp [(hp p h).factorization,Finsupp.single_apply]
    _ = _ := by simp

set_option maxRecDepth 8192 in
theorem reconstruct {a e : ℕ} {P : Finset ℕ} (ha : 0<a) (he : 2≤e)
    (pr : ∀p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (balance : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ∃ n, Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
      padicValNat 2 n=a ∧ n.factorization 257=e ∧ simple n 257=P := by
  classical
  let n := 2^a*257^e*(∏p∈P,p)
  have pp : (∏p∈P,p)≠0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (pr p hp).1.ne_zero)
  have hn0 : n≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) pp
  have hz : Nat.Prime 257 := by decide
  have h2 : 2∉P := fun h => (pr 2 h).2.1 rfl
  have h257 : 257∉P := fun h => (pr 257 h).2.2 rfl
  have fac (q : ℕ) : n.factorization q=(if 2=q then a else 0)+(if 257=q then e else 0)+(if q∈P then 1 else 0) := by
    dsimp only [n]
    rw [Nat.factorization_mul (by positivity) pp,Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply,Nat.prime_two.factorization_pow,hz.factorization_pow,Finsupp.single_apply,product_order (fun p hp => (pr p hp).1)]
  have pf : n.primeFactors=insert 2 (insert 257 P) := by
    ext q
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,fac]
    simp only [Finset.mem_insert]
    by_cases x : q=2
    · subst q;simp [ha.ne',h2]
    by_cases y : q=257
    · subst q;simp [show e≠0 by omega,h257]
    by_cases m : q∈P <;> simp [x,y,Ne.symm x,Ne.symm y,m]
  have f2 : n.factorization 2=a := by simp [fac,h2]
  have f257 : n.factorization 257=e := by simp [fac,h257]
  have fs (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    simp [fac,hp,Ne.symm (pr p hp).2.1,Ne.symm (pr p hp).2.2]
  have factored : (∏p∈n.primeFactors,(1+p^n.factorization p))=2*n := by
    rw [pf,Finset.prod_insert (by simp [h2]),Finset.prod_insert h257,f2,f257]
    have eqs : (∏p∈P,(1+p^n.factorization p))=∏p∈P,(p+1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [fs p hp,add_comm]
    rw [eqs]
    dsimp only [n]
    rw [pow_succ] at balance
    linarith only [balance]
  refine ⟨n,⟨?_,Nat.pos_of_ne_zero hn0⟩,?_,?_,f257,?_⟩
  · have z := (sum_udiv_eq_sum_proper_add hn0).symm.trans (sum_udiv_eq_prod hn0)
    omega
  · intro p
    constructor
    · rintro ⟨prp,nd,dvd⟩
      have hbig := (prp.pow_dvd_iff_le_factorization hn0).mp dvd
      by_contra h
      rw [fac] at hbig
      simp [Ne.symm nd,Ne.symm h] at hbig
      split_ifs at hbig <;> omega
    · rintro rfl
      exact ⟨hz,by decide,(hz.pow_dvd_iff_le_factorization hn0).mpr (by rw [f257];exact he)⟩
  · simpa only [Nat.factorization_def n Nat.prime_two] using f2
  · ext p
    simp only [simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton,pf,Finset.mem_insert]
    constructor
    · rintro ⟨⟨n2,x|y|m⟩,nz⟩
      · contradiction
      · contradiction
      · exact m
    · intro hp
      exact ⟨⟨(pr p hp).2.1,Or.inr (Or.inr hp)⟩,(pr p hp).2.2⟩

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.reconstruct
