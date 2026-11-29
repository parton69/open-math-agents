import Cert

/-! The prime components of a unitary perfect number furnish a weighted successor forest. -/
namespace OMA.UnitaryForest
set_option maxRecDepth 4096

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)

abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z} : Finset ℕ))

theorem prepare {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24 ≤ padicValNat 2 n) :
    Ctx (simple n 257) 257 ∧
    2 ≤ (65537/65536 : ℚ) * ∏ p ∈ simple n 257, weight p ∧
    (∏ p ∈ simple n 257, weight p) < 2 := by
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
  obtain ⟨hp,bal⟩ := kernel_balance_one hn hzpf (by decide) hs1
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
  have hm' : 24 ≤ m := by simpa [m,Nat.factorization_def n Nat.prime_two] using hm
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
  have s2 : 1 + 1 / (2:ℚ)^m ≤ 1 + 1 / 2^24 := by
    gcongr <;> norm_num
  have sz : 1 + 1 / (257:ℚ)^e ≤ 1 + 1 / 257^2 := by
    gcongr <;> norm_num
  have u : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ 65537/65536 :=
    (mul_le_mul s2 sz (by positivity) (by positivity)).trans (by norm_num)
  have v : 1 < (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have x : 0 < 1/(2:ℚ)^m := by positivity
    have y : 0 < 1/(257:ℚ)^e := by positivity
    nlinarith [mul_pos x y]
  exact ⟨hbal.symm.le.trans (mul_le_mul_of_nonneg_right u hpProd.le), by
    simpa only [one_mul,hbal] using (mul_lt_mul_of_pos_right v hpProd)⟩

theorem allowed {P : Finset ℕ} (C : Ctx P 257) (h5 : 5∈P) :
    ∀ p ∈ P, (decide (p≤5) || decide (p%3=1)) = true := by
  intro p hp
  by_cases h : p ≤ 5
  · simp [h]
  have h3 : ¬3 ∣ p := fun hd => by
    have := ((C.primes _ hp).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have no : ¬3 ∣ p+1 := fun hd => by
    have := C.unique 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 hd (by decide)
    omega
  have hp3 : p%3=1 := by omega
  simp [hp3]

end OMA.UnitaryForest
