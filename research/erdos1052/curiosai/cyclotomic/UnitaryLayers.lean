import Successive
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Lifting an exceptional prime in the binary source of a unitary perfect number.
The concrete z=257 obstruction motivates the general cyclotomic layers proved here. -/
namespace OMA.BinaryLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)
private abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun r => r∉({z}:Finset ℕ))

private theorem supplies {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz2 : z≠2)
    (hz3 : z≠3) (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) :
    (∀ q, q.Prime → q≠2 → q≠z → q∣2^(padicValNat 2 n)+1 → q∈simple n z) ∧
    (∀ q∈simple n z, ∀ r∈simple n z, 3∣q+1 → 3∣r+1 → q=r) := by
  have zn := (hs z).mpr rfl
  have hzpf : z∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,(dvd_pow_self z (by decide : 2≠0)).trans zn.2.2,hn.2.ne'⟩
  have single (p : ℕ) (hm : p∈n.primeFactors) (p2 : p≠2) (pz : p≠z) : n.factorization p=1 := by
    have hp:=Nat.prime_of_mem_primeFactors hm
    have hpos:=hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have no : ¬2≤n.factorization p := fun he => pz ((hs p).mp ⟨hp,p2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    omega
  obtain ⟨hp,bal⟩:=kernel_balance_one hn hzpf hz2 single
  have hK (p : ℕ) (pr : p.Prime) (hd : p∣z^n.factorization z) : p∈({z}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr hz).mp (pr.dvd_of_dvd_pow hd))
  obtain ⟨_,seed,uniq,_,_,_,_,_⟩:=facts hp hK bal
  exact ⟨fun p pr p2 pz h=>seed p pr p2 (by simpa using pz) (by simpa [Nat.factorization_def n Nat.prime_two] using h),
    fun p hp r hr=>uniq 3 Nat.prime_three (by decide) (by simpa using Ne.symm hz3) p hp r hr⟩

private theorem frobenius_strip {z x : ℕ} (hz : z.Prime) (t : ℕ) :
    z ∣ x^(z^t)+1 ↔ z∣x+1 := by
  have : Fact z.Prime := ⟨hz⟩
  have h (j : ℕ) : (x : ZMod z)^(z^j)=(x : ZMod z) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]

/-- The z-adic depth of an even exponent a produces that many different large
binary-source primes congruent to two modulo three. -/
theorem binary_layers {z a : ℕ} (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2)
    (ha : Even a) (ha0 : a≠0) (hd : z∣2^a+1) (t : ℕ) (ht : z^t∣a) :
    ∃ S : Finset ℕ, S.card=t ∧ ∀q∈S,q.Prime ∧ q%3=2 ∧ z<q ∧ q∣2^a+1 := by
  obtain ⟨b,he⟩:=ht
  have bn : b≠0 := fun h=>ha0 (by simp [he,h])
  have zo:=hz.odd_of_ne_two hz2
  have be : Even b := by
    have hmod := congrArg (·%2) he
    rw [Nat.mul_mod,(Nat.odd_iff.mp (zo.pow (n:=t)))] at hmod
    have hm:=Nat.even_iff.mp ha
    exact Nat.even_iff.mpr (by simpa [hm] using hmod.symm)
  let x:=2^b
  have xy : 2^a=x^(z^t) := by dsimp [x];rw [←pow_mul,he,Nat.mul_comm b]
  have xe : Even x := (by decide : Even 2).pow_of_ne_zero bn
  have xm : x%3=1 := by
    obtain ⟨j,hj⟩:=be
    change 2^b%3=1
    rw [hj,←two_mul,pow_mul,Nat.pow_mod]
    norm_num
  obtain ⟨S,hc,hs⟩:=successive_layers hz hz2 hz3 xe xm ((frobenius_strip hz t).mp (xy ▸ hd)) t
  refine ⟨S,hc,?_⟩
  intro q hq
  obtain ⟨pr,rr,ord,_,div,_⟩:=hs q hq
  have low:=Nat.le_of_dvd (show 0<q-1 by have := pr.two_le;omega) ord
  exact ⟨pr,rr,by omega,xy ▸ div⟩

/-- With a unique repeated odd prime z, the binary index has no squared z divisor
in this residue class, even when the odd component exponent is unrestricted. -/
theorem exceptional_square_excluded {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2) (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ha : Even (padicValNat 2 n)) (hd : z∣2^(padicValNat 2 n)+1) : ¬z^2∣padicValNat 2 n := by
  intro hh
  have z3 : z≠3 := fun e=>by simp [e] at hz3
  have a0 : padicValNat 2 n≠0 := fun e=>hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (by simpa [e] using hd))
  obtain ⟨S,hc,all⟩:=binary_layers hz hz2 hz3 ha a0 hd 2 hh
  obtain ⟨seed,uniq⟩:=supplies hn hz hz2 z3 hs
  have atmost : S.card≤1 := Finset.card_le_one.mpr (by
    intro q hq r hr
    obtain ⟨qp,qr,ql,qd⟩:=all q hq
    obtain ⟨rp,rr,rl,rd⟩:=all r hr
    have zz := hz.two_le
    exact uniq q (seed q qp (by omega) (by omega) qd) r (seed r rp (by omega) (by omega) rd) (by omega) (by omega))
  omega

/-- An additional, small simple prime congruent to two modulo three leaves no
room for even one new layer. -/
theorem exceptional_dvd_excluded_of_small {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2) (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)
    (ha : Even (padicValNat 2 n)) (hd : z∣2^(padicValNat 2 n)+1)
    (hp : p.Prime) (p2 : p≠2) (pr : p%3=2) (pl : p<z) (pd : p∣n) : ¬z∣padicValNat 2 n := by
  intro hh
  have z3 : z≠3 := fun e=>by simp [e] at hz3
  have a0 : padicValNat 2 n≠0 := fun e=>hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (by simpa [e] using hd))
  obtain ⟨S,hc,all⟩:=binary_layers hz hz2 hz3 ha a0 hd 1 (by simpa using hh)
  obtain ⟨q,hq⟩:=Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨qp,qr,ql,qd⟩:=all q hq
  obtain ⟨seed,uniq⟩:=supplies hn hz hz2 z3 hs
  have pm : p∈simple n z := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨hp,pd,hn.2.ne'⟩⟩,by simpa using pl.ne⟩
  have zz:=hz.two_le
  have eq:=uniq q (seed q qp (by omega) (by omega) qd) p pm (by omega) (by omega)
  omega

end OMA.BinaryLayers
#print axioms OMA.BinaryLayers.binary_layers
#print axioms OMA.BinaryLayers.exceptional_square_excluded
#print axioms OMA.BinaryLayers.exceptional_dvd_excluded_of_small
