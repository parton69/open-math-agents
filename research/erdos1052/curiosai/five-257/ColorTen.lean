import ColorPartition
import Cofactor

/-! The exact two-color charge balance at the tenth dyadic order of the exceptional exponent. -/
namespace OMA.UnitaryForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq)

set_option maxRecDepth 8192 in
theorem cofactor_color_ten {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=1024*v) (hv : Odd v) :
    ∃ F G : Finset ℕ, ∃ τ J : ℕ, ForestPartition (simple n 257) cofactor.primeFactors F G 257 ∧
      0<τ ∧ (cofactor:ℚ)*(∏p∈F,weight p)=2^τ*(257:ℚ)^J := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hc : cofactor ∣ 1+257^1024 := ⟨2,by decide⟩
  have hfull : cofactor ∣ 1+257^n.factorization 257 := by
    rw [he,pow_mul]
    exact hc.trans (by simpa [add_comm] using hv.nat_add_dvd_pow_add_pow (257^1024) 1)
  have h2 : ¬2∣cofactor := by decide
  have h257 : ¬257∣cofactor := by decide
  have hsq : Squarefree cofactor := Nat.squarefree_iff_prime_squarefree.mpr fun p hpr h => by
    have hpd := (dvd_mul_right p p).trans h
    have hp2 : p≠2 := fun e => h2 (e ▸ hpd)
    have hpz : p≠257 := fun e => h257 (e ▸ hpd)
    exact S_sq hp hK bal hpr hp2 (by simpa using hpz) (((h.trans hfull).mul_left _).mul_right _)
  obtain ⟨C,start⟩ := system257 hn hs
  have hroot {q : ℕ} (hq : q∈cofactor.primeFactors) :
      q∈simple n 257 ∧ ∀p∈simple n 257, ¬q∣p+1 := by
    have hd:=Nat.dvd_of_mem_primeFactors hq
    exact start q (Nat.prime_of_mem_primeFactors hq) (fun h => h2 (h ▸ hd))
      (fun h => h257 (h ▸ hd)) (hd.trans hfull)
  have hzP : 257∉simple n 257 := by simp [simple]
  obtain ⟨F,G,H⟩ := color_partition C hzP (fun _ h => (hroot h).1)
    (fun _ h => (hroot h).2)
  have hne : cofactor.primeFactors.Nonempty := by
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show cofactor≠1 by decide)
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩⟩
  refine ⟨F,G,(∏p∈F,(p+1)).factorization 2,(∏p∈F,(p+1)).factorization 257,H,H.two_order_pos hne,?_⟩
  have hprod := congrArg (Nat.cast : ℕ → ℚ) (Nat.prod_primeFactors_of_squarefree hsq)
  push_cast at hprod
  simpa only [hprod,Nat.cast_ofNat] using H.weight_eq hzP

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.cofactor_color_ten
