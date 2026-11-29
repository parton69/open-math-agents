import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-! Odd-prime successor valuation budgets for 3-free unitary perfect integers. -/
namespace OMA.FreyBound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact2_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound weight_eq)

def oddSupport (n : ℕ) := n.primeFactors.erase 2

def repeated (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ p^2∣n)

theorem repeated_spec {n : ℕ} (hn : n≠0) (p : ℕ) : p∈repeated n ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
  constructor
  · intro h
    obtain ⟨hp,hm⟩:=Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hp,hm⟩
  · rintro ⟨hp,ho,hd⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2≠0)).trans hd,hn⟩,ho,hd⟩

theorem two_lower {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) : 125≤n.factorization 2 := by
  rw [fact2_eq]
  exact lower_bound h (repeated_spec h.2.ne') h3

theorem twice_powers {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (hp : p∈n.primeFactors) (hm : p%3=2) : n.factorization p%2=0 :=
  (branch_none h (repeated_spec h.2.ne') h3).2.2.2.1 p hp hm

theorem bound_card {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {q : ℕ} (hq : q.Prime) (hne : q≠2) :
    ((oddSupport n).filter (fun p=>q∣p^n.factorization p+1)).card≤n.factorization q := by
  let t:=(oddSupport n).filter (fun p=>q∣p^n.factorization p+1)
  have hs : t⊆n.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _)
  have hprod : q^t.card∣∏p∈n.primeFactors,(1+p^n.factorization p) := by
    have ht : (∏p∈t,q)∣∏p∈t,(1+p^n.factorization p) := Finset.prod_dvd_prod_of_dvd _ _ (fun p hp=> by
      simpa only [Nat.add_comm] using (Finset.mem_filter.mp hp).2)
    simpa only [Finset.prod_const] using ht.trans (Finset.prod_dvd_prod_of_subset t n.primeFactors _ hs)
  rw [prod_eq_two_mul h] at hprod
  have hq2 : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hne
  exact (hq.pow_dvd_iff_le_factorization h.2.ne').mp ((hq2.pow_left _).dvd_of_dvd_mul_left hprod)

def w (x : ℕ) : ℚ := 1+1/(x:ℚ)

theorem w_one_le (x : ℕ) : 1≤w x := by
  unfold w
  exact le_add_of_nonneg_right (by positivity)

theorem w_anti {x y : ℕ} (hx : 0<x) (hle : x≤y) : w y≤w x := by
  unfold w
  exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hle)) _

theorem w_positive (x : ℕ) : 0<w x := lt_of_lt_of_le (by norm_num) (w_one_le x)

theorem weight {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    w (2^n.factorization 2) * ∏p∈oddSupport n,w (p^n.factorization p)=2 := by
  simpa only [w,oddSupport,Nat.cast_pow,Nat.cast_ofNat] using weight_eq h

end OMA.FreyBound

/-! Assign an abundance premium to each charged small prime, with an elementary bound at every component. -/
namespace OMA.FreyBound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (one_le_prod_rat prod_le_of_subset_rat)

def step (p : ℕ) := if p%3=1 then 1 else 2

def minimum (H : Finset ℕ) (p : ℕ) := if p∈H then 2*step p else step p

def base (H : Finset ℕ) (p : ℕ) := p^minimum H p

theorem factor_ge {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n) (hp : p∈oddSupport n)
    (H : Finset ℕ) (hh : ∀q∈H,step q<n.factorization q) :
    minimum H p≤n.factorization p ∧ (minimum H p=n.factorization p ∨ minimum H p+step p≤n.factorization p) := by
  have hpn:=Finset.mem_of_mem_erase hp
  have hpr:=Nat.prime_of_mem_primeFactors hpn
  have hd:=Nat.dvd_of_mem_primeFactors hpn
  have he:=hpr.factorization_pos_of_dvd h.2.ne' hd
  have hnot : p%3≠0 := by
    intro hmod
    have hdiv : 3∣p := Nat.dvd_of_mod_eq_zero hmod
    exact h3 (hdiv.trans hd)
  by_cases hH : p∈H <;> by_cases hm : p%3=1
  · have hr:=hh p hH
    simp only [minimum,hH,if_pos,step,hm] at hr ⊢
    omega
  · have hr:=hh p hH
    have hh':=twice_powers h h3 hpn (by omega : p%3=2)
    simp only [minimum,hH,if_pos,step,hm,if_false] at hr ⊢
    omega
  · simp only [minimum,hH,if_false,step,hm,if_true];omega
  · have hh':=twice_powers h h3 hpn (by omega : p%3=2)
    simp only [minimum,hH,if_false,step,hm,if_false];omega

end OMA.FreyBound

/-! Rational multiplicative prices for odd-prime supply constraints. -/
namespace OMA.FreyBound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (one_le_prod_rat)

def charge (S : Finset ℕ) (price : ℕ → ℚ) (x : ℕ) : ℚ :=
  ∏ q ∈ S, price q ^ (1+x).factorization q

theorem charge_one {S : Finset ℕ} {price : ℕ → ℚ}
    (hp : ∀ q∈S, 1 ≤ price q) (x : ℕ) : 1 ≤ charge S price x :=
  one_le_prod_rat _ _ (fun q hq => one_le_pow₀ (hp q hq))

theorem supplier_sum {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ho : q≠2) :
    (∑p∈oddSupport n,(1+p^n.factorization p).factorization q) ≤ n.factorization q := by
  calc
    _ ≤ ∑p∈n.primeFactors,(1+p^n.factorization p).factorization q :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = n.factorization q := by
      rw [←Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul hn,
        Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
        Finsupp.single_apply,if_neg (Ne.symm ho),zero_add]

theorem total_charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (price : ℕ → ℚ) (caps : ℕ → ℕ) (hp : ∀ q∈S, 1 ≤ price q)
    (hc : ∀ q∈S, q≠2 ∧ n.factorization q ≤ caps q) :
    (∏p∈oddSupport n,charge S price (p^n.factorization p)) ≤ ∏ q∈S,price q^caps q := by
  unfold charge
  rw [Finset.prod_comm]
  apply Finset.prod_le_prod
  · intro q hq
    exact Finset.prod_nonneg fun p _ => pow_nonneg ((by norm_num : (0:ℚ)≤1).trans (hp q hq)) _
  · intro q hq
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (hp q hq) ((supplier_sum hn (hc q hq).1).trans (hc q hq).2)

def upper (H S : Finset ℕ) (price : ℕ → ℚ) (p : ℕ) : ℚ :=
  max (w (base H p) / charge S price (base H p))
    (if p∈S then 1 else w (base H p*p^step p))

theorem component_price {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (H S : Finset ℕ) (price : ℕ → ℚ) (hs : ∀ q∈S, n.factorization q ≤ step q)
    (hh : ∀ q∈H, step q < n.factorization q) (hp : ∀ q∈S, 1 ≤ price q)
    {p : ℕ} (inN : p∈oddSupport n) :
    w (p^n.factorization p) ≤ upper H S price p * charge S price (p^n.factorization p) := by
  obtain ⟨_,hm | hg⟩ := factor_ge hn h3 inN H hh
  · rw [←hm]
    change w (base H p) ≤ _ * charge S price (base H p)
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (charge_one hp _))).mp
    exact le_max_left _ _
  · have ppos := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase inN)).pos
    have step_pos : 0<step p := by unfold step;split <;> decide
    have small : step p ≤ minimum H p := by unfold minimum;split <;> omega
    have notS : p∉S := fun hs' => by have := hs p hs';omega
    have upper' : w (base H p*p^step p) ≤ upper H S price p := by
      unfold upper
      rw [if_neg notS]
      exact le_max_right _ _
    have ge : base H p*p^step p ≤ p^n.factorization p := by
      rw [base,←pow_add]
      exact Nat.pow_le_pow_right ppos hg
    exact ((w_anti (Nat.mul_pos (pow_pos ppos _) (pow_pos ppos _)) ge).trans upper').trans
      (le_mul_of_one_le_right ((w_positive _).le.trans upper') (charge_one hp _))

theorem abundance_price {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (H S : Finset ℕ) (price : ℕ → ℚ) (hs : ∀ q∈S, q≠2 ∧ n.factorization q ≤ step q)
    (hh : ∀ q∈H, step q < n.factorization q) (hp : ∀ q∈S, 1 ≤ price q) :
    2 ≤ w (2^n.factorization 2) * (∏p∈oddSupport n,upper H S price p) * ∏q∈S,price q^step q := by
  have hu (p:ℕ) : 0≤upper H S price p := by
    apply le_trans _ (le_max_right _ _)
    split
    · norm_num
    · exact (w_positive _).le
  have a := Finset.prod_le_prod (fun p (_ : p∈oddSupport n) => (w_positive (p^n.factorization p)).le)
    (fun p h => component_price hn h3 H S price (fun q hq => (hs q hq).2) hh hp h)
  rw [Finset.prod_mul_distrib] at a
  have hcharge := total_charge hn S price step hp hs
  rw [←weight hn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left hcharge (Finset.prod_nonneg fun p _ => hu p))) (w_positive _).le

end OMA.FreyBound

/-! Incompatible minimum-exponent patterns and the product of their admissible rational prices. -/
namespace OMA.FreyBound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (prod_le_of_subset_rat one_le_prod_rat)

theorem conflict_missing {n q cap : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q≠2) (E : Finset ℕ) (expo : ℕ → ℕ)
    (bound : (∀ p∈E, p∈oddSupport n ∧ n.factorization p=expo p) → n.factorization q ≤ cap)
    (excess : cap < ∑p∈E,(1+p^expo p).factorization q) :
    ∃ p∈E, ¬(p∈oddSupport n ∧ n.factorization p=expo p) := by
  by_contra! hall
  have subset : E ⊆ oddSupport n := fun p hp => (hall p hp).1
  have ht : (∑p∈E,(1+p^expo p).factorization q) ≤ n.factorization q := calc
    _ = ∑p∈E,(1+p^n.factorization p).factorization q := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hall p hp).2]
    _ ≤ ∑p∈oddSupport n,(1+p^n.factorization p).factorization q := Finset.sum_le_sum_of_subset subset
    _ ≤ _ := supplier_sum hn hq
  exact (Nat.not_lt_of_le (ht.trans (bound hall))) excess

/-- Every obstruction requires at least one absent minimum. Its price may be
shared across all absent minima provided each vertex can afford its incident prices. -/
theorem priced_cover {ι : Type*}
    (edges : Finset ι) (missing : Finset ℕ) (vertices : ι → Finset ℕ)
    (price : ι → ℚ) (budget : ℕ → ℚ) (hp : ∀e∈edges, 1 ≤ price e)
    (hit : ∀e∈edges, ∃p∈missing,p∈vertices e)
    (canPay : ∀p∈missing,(∏e∈edges,if p∈vertices e then price e else 1) ≤ budget p) :
    (∏e∈edges,price e) ≤ ∏p∈missing,budget p := by
  classical
  let cost (e : ι) (p : ℕ) := if p∈vertices e then price e else 1
  have hc (e : ι) (he : e∈edges) (p : ℕ) : 1 ≤ cost e p := by
    dsimp [cost]
    split
    · exact hp e he
    · rfl
  calc
    _ ≤ ∏e∈edges,∏p∈missing,cost e p := by
      apply Finset.prod_le_prod (fun e he => (by norm_num : (0:ℚ)≤1).trans (hp e he))
      intro e he
      obtain ⟨p,hm,hv⟩ := hit e he
      have hs := prod_le_of_subset_rat (cost e) (Finset.singleton_subset_iff.mpr hm) (fun a _ => hc e he a)
      simpa [cost,hv] using hs
    _ = ∏p∈missing,∏e∈edges,cost e p := Finset.prod_comm
    _ ≤ _ := Finset.prod_le_prod (fun p _ => Finset.prod_nonneg (fun e he => ((by norm_num : (0:ℚ)≤1).trans (hc e he p)))) canPay

/-- The tail product over repeated prime powers is bounded even when their number is unknown. -/
theorem square_tail (s : Finset ℕ) (T : ℕ) (hT : 0<T) (large : ∀p∈s,T<p) :
    (∏p∈s,w (p^2)) ≤ ((T:ℚ)+1)/T := by
  induction s using Finset.induction_on_min generalizing T with
  | empty =>
    simp only [Finset.prod_empty]
    apply (le_div_iff₀ (by exact_mod_cast hT : (0:ℚ)<T)).mpr
    linarith
  | insert p s hmin ih =>
    have hp := large p (Finset.mem_insert_self p s)
    have hpos : 0<p := by omega
    have rest := ih p hpos (fun q hq => hmin q hq)
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have tt : (0:ℚ)<T := by exact_mod_cast hT
    have step : w (p^2)*(((p:ℚ)+1)/p) ≤ (p:ℚ)/(p-1) := by
      unfold w
      push_cast
      apply (le_div_iff₀ (by linarith)).mpr
      field_simp [show (0:ℚ)<p by linarith]
      <;> nlinarith only [pp]
    have monot : (p:ℚ)/(p-1) ≤ ((T:ℚ)+1)/T := by
      apply (div_le_div_iff₀ (by linarith) tt).mpr
      have ht : (T:ℚ)+1 ≤ p := by exact_mod_cast (show T+1≤p by omega)
      nlinarith
    rw [Finset.prod_insert (fun hm => (lt_irrefl p) (hmin p hm))]
    exact ((mul_le_mul_of_nonneg_left rest (w_positive _).le).trans step).trans monot
end OMA.FreyBound

#print axioms OMA.FreyBound.abundance_price
#print axioms OMA.FreyBound.conflict_missing
#print axioms OMA.FreyBound.priced_cover
#print axioms OMA.FreyBound.square_tail
