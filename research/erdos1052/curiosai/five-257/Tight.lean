import Bal
import Sources

/-! The exact 257 and 2 ratio bounds and seed-specific terminal restrictions. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts S_sq one_add_pow_dvd_of_odd_mul)
set_option maxRecDepth 8192

theorem balance257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    :
    (∀ p ∈ simple n 257, p.Prime ∧ p ≠ 2) ∧
    (2^n.factorization 2+1)*(1+257^n.factorization 257)*∏ p∈simple n 257,(p+1) =
      2^(n.factorization 2+1)*257^n.factorization 257*∏ p∈simple n 257,p := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs1 (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hpz : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hpz ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  exact kernel_balance_one hn hzpf (by decide) hs1

theorem prepareTight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 56 ≤ padicValNat 2 n) (he8 : 8 ∣ n.factorization 257) :
    Ctx (simple n 257) 257 ∧
    2 ≤ ((10^16+1)/10^16 : ℚ) * ∏ p ∈ simple n 257, weight p ∧
    (∏ p ∈ simple n 257, weight p) < 2 := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have he' : 8 ≤ n.factorization 257 := Nat.le_of_dvd (by omega) he8
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 257^n.factorization 257) : c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨mem,_,un,_,_,sq,_,_⟩ := facts hp hK bal
  have C : Ctx (simple n 257) 257 := ⟨hz,by decide,hp,
    fun c hc h2 hz => mem c hc h2 (by simpa using hz),
    fun c hc h2 hz => un c hc h2 (by simpa using hz),
    fun c hc h2 hz => sq c hc h2 (by simpa using hz)⟩
  refine ⟨C,?_⟩
  let m := n.factorization 2
  let e := n.factorization 257
  have hm' : 56 ≤ m := by simpa [m,Nat.factorization_def n Nat.prime_two] using hm
  have small : 0 < (∏ p ∈ simple n 257, (p:ℚ)) :=
    Finset.prod_pos fun p h => by exact_mod_cast (C.primes p h).1.pos
  have weight_form : (∏ p ∈ simple n 257, weight p) =
      (∏ p ∈ simple n 257, ((p:ℚ)+1)) / (∏ p ∈ simple n 257, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (C.primes p hp).1.ne_zero
    unfold weight
    field_simp
  have hq := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at hq
  change ((2:ℚ)^m+1)*(1+257^e)*(∏ p ∈ simple n 257, ((p:ℚ)+1)) =
    2^(m+1)*257^e*(∏ p ∈ simple n 257, (p:ℚ)) at hq
  have hbal : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏ p ∈ simple n 257, weight p) = 2 := by
    rw [weight_form]
    field_simp
    rw [pow_succ] at hq
    linarith only [hq]
  have hpProd : 0 < ∏ p ∈ simple n 257, weight p := Finset.prod_pos fun _ _ => by unfold weight; positivity
  have s2 : 1 + 1 / (2:ℚ)^m ≤ 1 + 1 / 2^56 := by
    gcongr <;> norm_num
  have sz : 1 + 1 / (257:ℚ)^e ≤ 1 + 1 / 257^8 := by
    gcongr <;> norm_num
  have u : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ (10^16+1)/10^16 :=
    (mul_le_mul s2 sz (by positivity) (by positivity)).trans (by norm_num)
  have v : 1 < (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have x : 0 < 1/(2:ℚ)^m := by positivity
    have y : 0 < 1/(257:ℚ)^e := by positivity
    nlinarith [mul_pos x y]
  exact ⟨hbal.symm.le.trans (mul_le_mul_of_nonneg_right u hpProd.le), by
    simpa only [one_mul,hbal] using (mul_lt_mul_of_pos_right v hpProd)⟩

end OMA.UnitaryForest

namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq one_add_pow_dvd_of_odd_mul)

theorem eight_dvd_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (he : Even (n.factorization 257)) :
    8 ∣ n.factorization 257 := by
  let e := n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^e) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_,_,_,_,_,sq,start',_⟩ := facts hp hK bal
  change 8∣e
  by_contra h8
  have h2 : 2∣e := even_iff_two_dvd.mp he
  rcases (by omega : e%4=2 ∨ e%8=4) with h | h
  · have hseed := one_add_pow_dvd_of_odd_mul (z:=257) (e0:=2) h
    have h25 := (by decide : 5*5 ∣ 1+257^2).trans hseed
    exact S_sq hp hK bal (by decide : Nat.Prime 5) (by decide) (by decide)
      ((h25.mul_left _).mul_right _)
  · have hseed := one_add_pow_dvd_of_odd_mul (z:=257) (e0:=4) h
    have h17 := (by decide : 17∣1+257^4).trans hseed
    have h17P := start' 17 (by decide) (by decide) (by decide) h17
    exact sq 3 (by decide) (by decide) (by decide) 17 h17P (by decide)

theorem true_terminals {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : 10≤padicValNat 2 n) (ha8 : padicValNat 2 n % 16 = 8)
    (he : Even (n.factorization 257)) : Terminals (simple n 257) := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hm : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have he2 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 257) hn.2.ne').mp
    ((hs 257).mpr rfl).2.2
  exact terminal_pair hp (by omega) (by omega) (by omega) (eight_dvd_even hn hs he) bal

#print axioms true_terminals
end OMA.UnitaryForest
