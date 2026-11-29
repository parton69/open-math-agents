import Tight
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A dyadic refinement of terminal supply and the induced residue on simple children. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

theorem two_adic_order {q t : ℕ} [Fact q.Prime] (hq : q≠2) {x : ZMod q}
    (hneg : x^(2^t : ℕ) = -1) : 2^(t+1)∣q-1 := by
  have hp := (Fact.out : q.Prime)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : x^(2^t : ℕ) ≠ 1 := by
    intro h
    have hz : ((2:ℕ):ZMod q)=0 := by rw [Nat.cast_ofNat]; linear_combination hneg-h
    exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hfull : x^(2^(t+1) : ℕ)=1 := by rw [pow_succ (2:ℕ),pow_mul,hneg];norm_num
  have hord : orderOf x=2^(t+1) := orderOf_eq_prime_pow hn hfull
  have hne : x≠0 := by intro h; rw [h] at hfull; simp at hfull
  exact hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

theorem dyadic_seed {q b t e : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (ht : 2^t∣e) (hs : q∣b^e+1) : 2^(t+1)∣q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,rfl⟩ := ht
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hc
  apply two_adic_order (x:=(b:ZMod q)^u) hq2
  rw [←pow_mul,Nat.mul_comm u]
  linear_combination hc

theorem thirtytwo_of_two_seed {q a : ℕ} (hq : q.Prime) (hq2 : q≠2) (ha : 8∣a)
    (hseed : q∣2^a+1) : q%32=1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h16 := sixteen_of_seed hq hq2 ha hseed
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl (by omega))
  obtain ⟨u,rfl⟩ := ha
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  push_cast at hc
  have hy : r^2=(2:ZMod q) := by simpa [pow_two] using hr.symm
  have h32 : 2^(4+1)∣q-1 := by
    apply two_adic_order (x:=r^u) hq2
    rw [←pow_mul,show u*2^4=2*(8*u) by ring, pow_mul,hy]
    linear_combination hc
  norm_num at h32
  have := hq.two_le
  omega

set_option maxRecDepth 4096 in
theorem sixteen_dvd_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) : 16∣n.factorization 257 := by
  have h8 := eight_dvd_even hn hs he
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨nxt,_,_,_,_,sq,start',_⟩ := facts hp hK bal
  by_contra h16
  have hr := one_add_pow_dvd_of_odd_mul (z:=257) (e0:=8) (show n.factorization 257%(2*8)=8 by omega)
  have h193 := start' 193 (by decide) (by decide) (by decide) ((by decide : 193∣1+257^8).trans hr)
  have h97 := nxt 97 (by decide) (by decide) (by decide) 193 h193 (by decide)
  exact sq 7 (by decide) (by decide) (by decide) 97 h97 (by decide)

theorem actual_terminal_congruence {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : 8∣padicValNat 2 n) (he : Even (n.factorization 257))
    (hq : q∈simple n 257) (ht : ∀ r∈simple n 257, ¬q∣r+1) : q%32=1 := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  obtain ⟨hpr,h2⟩ := hp q hq
  have source : q∣(2^n.factorization 2+1)*(1+257^n.factorization 257) := by
    have hd : q∣2^(n.factorization 2+1)*257^n.factorization 257*∏ p∈simple n 257,p :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) hq) _
    rw [←bal] at hd
    refine (hpr.dvd_mul.mp hd).resolve_right ?_
    intro h
    obtain ⟨r,hr,hd⟩ := (hpr.prime.dvd_finsetProd_iff (fun r => r+1)).mp h
    exact ht r hr hd
  rcases hpr.dvd_mul.mp source with hl | hr
  · exact thirtytwo_of_two_seed hpr h2 ((Nat.factorization_def n Nat.prime_two).symm ▸ ha) hl
  · have hd := dyadic_seed (t:=4) hpr h2 (sixteen_dvd_even hn hs he)
      (by simpa [add_comm] using hr : q∣257^n.factorization 257+1)
    norm_num at hd
    have := hpr.two_le
    omega

theorem terminal_children {q m j : ℕ} (hq : q%32=1) (hchildren : q+1=2*257^j*m) :
    m%16=1 := by
  have hz : (257^j*m)%16=m%16 := by
    rw [Nat.mul_mod,Nat.pow_mod 257 j 16,show 257%16=1 by decide,one_pow,show 1%16=1 by decide,one_mul,Nat.mod_mod]
  rw [mul_assoc] at hchildren
  have hhalf : (q+1)/2=257^j*m := by omega
  rw [←hz,←hhalf]
  omega

#print axioms actual_terminal_congruence
#print axioms terminal_children
end OMA.UnitaryForest
