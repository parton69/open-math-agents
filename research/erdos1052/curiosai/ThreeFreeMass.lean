import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Two reciprocal mass obstructions on the repeated odd primes of a 3-free unitary perfect number.
Uses the path and Euler estimates from @adammcarter's merged reductions and the 3-free lower
bound in the sibling R1.H4.R1 reduction. The mod-3 grouping of path starts also appears in
@AtTheGallows' event note 208564. The two conclusions below bound reciprocal masses for all
sizes of repeated support, including the mass after 5 is removed. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

namespace OMA.CuriosaDensity

lemma union_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i < 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h := hf a (mem_insert_self _ _)
    have h' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht := sum_nonneg fun i hi => (h' i hi).1
    rw [sum_insert ha, prod_insert ha]
    exact le_trans (by nlinarith [mul_nonneg h.1 ht]) (mul_le_mul_of_nonneg_left (ih h') (by linarith))

lemma invprod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (b : ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hsum : ∑ i ∈ s, f i ≤ b) (hb : b < 1) :
    ∏ i ∈ s, (1 - f i)⁻¹ ≤ 1 / (1 - b) := by
  have hf' (i) (hi : i ∈ s) : 0 ≤ f i ∧ f i < 1 :=
    ⟨hf i hi, lt_of_le_of_lt (single_le_sum hf hi) (hsum.trans_lt hb)⟩
  rw [prod_inv_distrib, ← one_div]
  apply one_div_le_one_div_of_le (by linarith)
  exact le_trans (by linarith) (union_bound s f hf')

lemma smooth_factor_budget (S U : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hR : ∑ z ∈ S, 1 / (z : ℚ) ≤ 2/17) :
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 2)) ≤ 15/11 := by
  have heuler := smooth_recip S hS (insert 1 U) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨one_ne_zero, fun r hr hd => False.elim (hr.not_dvd_one hd)⟩
    · exact ⟨(hU u h).1, (hU u h).2.2⟩)
  have h1 : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  rw [sum_insert h1] at heuler
  simp only [Nat.cast_one, div_one] at heuler
  have he := invprod_le S (fun z => 1 / (z : ℚ)) (2/17) (by intros; positivity) hR (by norm_num)
  have heq : (∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) = ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) := by
    apply prod_congr rfl
    intro z hz
    have h : (1 : ℚ) < z := by exact_mod_cast (hS z hz).one_lt
    field_simp
  rw [heq] at he
  have htwo : ∑ u ∈ U, 2 / (u : ℚ) ≤ 4/15 := by
    simp_rw [show ∀ u : ℕ, 2 / (u : ℚ) = 2 * (1 / (u : ℚ)) from fun u => by ring]
    rw [← mul_sum]
    linarith
  have hu := invprod_le U (fun u => 2 / (u : ℚ)) (4/15) (by intros; positivity) htwo (by norm_num)
  refine le_trans (le_of_eq (prod_congr rfl fun u hu' => ?_)) (hu.trans (by norm_num))
  have h0 : (u : ℚ) ≠ 0 := by exact_mod_cast (hU u hu').1
  rw [one_sub_div h0, inv_div]

lemma nleaf_mass {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime)
    (hR : ∑ z ∈ N, 1 / (z : ℚ) ≤ 2/17) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      15/11 := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  · exact smooth_factor_budget N _ hN (fun u hu' => (h3 u hu').2) hR

theorem repeated_mass_three_free {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    2/17 < ∑ z ∈ S, 1 / (z : ℚ) := by
  by_contra! hR
  have h125 := R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound h hS h3
  have h2 := two_dvd_of_isUnitaryPerfect h
  obtain ⟨K,K',P,hP,hK,_,hratio,E,hPm⟩ := setup7 h hS h2
  have hK0 : 0 < K := by
    by_contra! hz
    have he : K = 0 := by omega
    exact ((hS 2).mp (hK 2 Nat.prime_two (by simp [he]))).2.1 rfl
  let B (p : ℕ) : ℚ := if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hp3 (p) (hp : p ∈ P) : p ≠ 3 := fun he => h3 (he ▸ ((hPm p).mp hp).2.2.1)
  have hB p (hp : p ∈ P) : B p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := if_neg (hp3 p hp)
  obtain ⟨L,hLP,hL,htwo⟩ := master_gen hP hK hK0 E B (fun p hp => by
    rw [hB p hp]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun _ _ c hc _ _ hne => False.elim (hne (hB c hc)))
  let v (q : ℕ) := (q + 1) / 2 ^ (q + 1).factorization 2
  let M := L.filter (fun p => v p = 1)
  let A := L.filter (fun p => ¬v p = 1)
  have hLM (q) (hq : q ∈ M) := mem_filter.mp hq
  have hLA (q) (hq : q ∈ A) := mem_filter.mp hq
  have hBpos (q) (hq : q ∈ L) : 0 < B q := by
    rw [hB q (hLP hq)]
    have hq' : (1 : ℚ) < q := by exact_mod_cast (hP q (hLP hq)).1.one_lt
    exact div_pos (by linarith) (by linarith)
  have hm := mersenne_bound B M (fun q hq => (hP q (hLP (hLM q hq).1)).1)
    (fun q hq => by
      have he := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
      change 2^(q+1).factorization 2 * v q = q+1 at he
      rw [(hLM q hq).2, mul_one] at he
      exact ⟨_,he.symm⟩)
    (fun q hq => ⟨hBpos _ (hLM q hq).1, (hB _ (hLP (hLM q hq).1)).le⟩) (by norm_num [B])
  have ha := nleaf_mass (fun z hz => ((hS z).mp hz).1) hR A (fun q hq => by
    have hp := hP q (hLP (hLA q hq).1)
    exact ⟨by have := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2); omega,
      (hLA q hq).2, hL q (hLA q hq).1⟩)
  have heqA : (∏ q ∈ A, B q) = ∏ q ∈ A, (((q : ℚ)+1)/((q : ℚ)-1)) :=
    prod_congr rfl (fun q hq => hB q (hLP (hLA q hq).1))
  rw [← heqA] at ha
  have heq : (∏ q ∈ M, B q) * (∏ q ∈ A, B q) = ∏ q ∈ L, B q :=
    prod_filter_mul_prod_filter_not _ _ _
  have hupper := mul_le_mul hm ha (prod_nonneg fun q hq => (hBpos _ (hLA q hq).1).le) (by norm_num [B])
  rw [heq] at hupper
  norm_num [B] at hupper
  have hrz : ∀ z ∈ S, 1 / (z : ℚ) ≤ 2/17 := fun z hz =>
    (single_le_sum (f := fun z : ℕ => 1 / (z : ℚ)) (fun i _ => by positivity) hz).trans hR
  have hsquare : ∑ z ∈ S, 1/(z : ℚ)^2 ≤ (2/17)^2 := by
    calc _ ≤ ∑ z ∈ S, (2/17)*(1/(z : ℚ)) := sum_le_sum fun z hz => by
              rw [show 1/(z : ℚ)^2 = (1/(z : ℚ))*(1/(z : ℚ)) by ring]
              exact mul_le_mul_of_nonneg_right (hrz z hz) (by positivity)
      _ ≤ _ := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left hR (by norm_num)
  have hk := one_sub_sum_mul_prod_le S (fun z => 1/(z : ℚ)^2) (by intros; positivity)
  have hkprod : 0 ≤ ∏ z ∈ S, (1+1/(z : ℚ)^2) := prod_nonneg fun z _ => by positivity
  have hk' : (K' : ℚ)/K ≤ 289/285 := hratio.trans (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsquare) hkprod])
  have hm11 : (2 : ℚ)^11 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) (by omega)
  have htwofac : 1+1/(2 : ℚ)^padicValNat 2 n ≤ 2049/2048 := by
    have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2^11) hm11
    simp only [one_div] at *; norm_num at hu; linarith
  have hh := mul_le_mul htwofac hk' (by positivity) (by norm_num)
  have hh' := mul_le_mul hh hupper (prod_nonneg (fun q hq => (hBpos q hq).le)) (by norm_num)
  linarith
end OMA.CuriosaDensity

namespace OMA.CuriosaDensity

def weight (u : ℕ) : ℚ := if u % 3 = 1 then 4/(3*(u:ℚ)) else 2/(3*(u:ℚ))

lemma mod_fiber_product {N : Finset ℕ} (h3N : 3 ∉ N)
    (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤ D)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    exact h3N (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))
  refine (Finset.prod_le_prod (g := fun u : ℕ => (1 - weight u)⁻¹)
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    refine (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11.fiber3
      (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)).trans (le_of_eq ?_)
    unfold weight
    have h4 : 3*(u:ℚ)-4 ≠ 0 := by linarith
    have h2 : 3*(u:ℚ)-2 ≠ 0 := by linarith
    split_ifs <;> rw [one_sub_div (by positivity), inv_div] <;> field_simp [h4,h2] <;> ring
  · exact invprod_le _ _ _ (by intro u hu; unfold weight; split_ifs <;> positivity)
      (hD U fun u hu => (h3 u hu).2.2) hD1

lemma tail_charge_budget (S U : Finset ℕ) (hS : ∀ z ∈ S, z.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hR : ∑ z ∈ S.erase 5, 1/(z:ℚ) ≤ 1/40) :
    ∑ u ∈ U, weight u ≤ 142/585 := by
  let T := insert 5 (S.erase 5)
  have ht (r) (hr : r ∈ S) : r ∈ T := by by_cases he : r = 5 <;> simp_all [T]
  have hU' (u) (hu : u ∈ U) : u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ T :=
    ⟨(hU u hu).1, fun r hr hd => ht r ((hU u hu).2.2 r hr hd)⟩
  let V := (U.erase 5)
  have h5V : 5 ∉ V := notMem_erase 5 U
  have h1V : 1 ∉ insert 5 V := by
    simp [V]; intro h; exact (hU 1 h).2.1 rfl
  have he := smooth_recip T (by intro z hz; rcases mem_insert.mp hz with rfl|hz; norm_num; exact hS _ (mem_of_mem_erase hz))
    (insert 1 (insert 5 V)) (by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨one_ne_zero, fun r hr hd => False.elim (hr.not_dvd_one hd)⟩
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨by norm_num, fun r hr hd => mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd))⟩
      · exact hU' u (mem_of_mem_erase hu))
  rw [sum_insert h1V, sum_insert h5V] at he
  change _ ≤ ∏ z ∈ insert 5 (S.erase 5), _ at he
  rw [prod_insert (notMem_erase _ _)] at he
  have he' := invprod_le (S.erase 5) (fun z => 1/(z:ℚ)) (1/40) (by intros; positivity) hR (by norm_num)
  have heq : (∏ z ∈ S.erase 5, (1 - 1/(z:ℚ))⁻¹) = ∏ z ∈ S.erase 5, ((z:ℚ)/((z:ℚ)-1)) := by
    apply prod_congr rfl; intro z hz
    have hz0 : (z:ℚ) ≠ 0 := by exact_mod_cast (hS z (mem_of_mem_erase hz)).ne_zero
    rw [one_sub_div hz0, inv_div]
  rw [heq] at he'
  have hsum : ∑ u ∈ V, 1/(u:ℚ) ≤ 16/195 := by
    norm_num at he he'; simp only [one_div]; linarith
  have wpos (u : ℕ) : 0 ≤ weight u := by unfold weight; split_ifs <;> positivity
  have hsub : U ⊆ insert 5 V := by intro z hz; by_cases he : z = 5 <;> simp_all [V]
  have boundV : ∑ u ∈ V, weight u ≤ (4/3) * (∑ u ∈ V, 1/(u:ℚ)) := by
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    unfold weight
    split_ifs
    · exact le_of_eq (by ring)
    · have hpos : 0 ≤ (1/(u:ℚ)) := by positivity
      rw [show 2 / (3 * (u:ℚ)) = 2/3*(1/(u:ℚ)) by ring]
      linarith
  calc ∑ u ∈ U, weight u ≤ ∑ u ∈ insert 5 V, weight u :=
        sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => wpos i
    _ ≤ _ := by rw [sum_insert h5V, show weight 5 = 2/15 by norm_num [weight]]; linarith

theorem reciprocal_tail_outside_five {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    1/40 < ∑ z ∈ S.erase 5, 1 / (z : ℚ) := by
  by_contra! hR
  have h125 := R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound h hS h3
  have h2 := two_dvd_of_isUnitaryPerfect h
  obtain ⟨K,K',P,hP,hK,_,hratio,E,hPm⟩ := setup7 h hS h2
  have hK0 : 0 < K := by
    by_contra! hz
    have he : K = 0 := by omega
    exact ((hS 2).mp (hK 2 Nat.prime_two (by simp [he]))).2.1 rfl
  let B (p : ℕ) : ℚ := if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hp3 (p) (hp : p ∈ P) : p ≠ 3 := fun he => h3 (he ▸ ((hPm p).mp hp).2.2.1)
  have hB p (hp : p ∈ P) : B p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := if_neg (hp3 p hp)
  obtain ⟨L,hLP,hL,htwo⟩ := master_gen hP hK hK0 E B (fun p hp => by
    rw [hB p hp]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun _ _ c hc _ _ hne => False.elim (hne (hB c hc)))
  let v (q : ℕ) := (q + 1) / 2 ^ (q + 1).factorization 2
  let M := L.filter (fun p => v p = 1)
  let A := L.filter (fun p => ¬v p = 1)
  have hLM (q) (hq : q ∈ M) := mem_filter.mp hq
  have hLA (q) (hq : q ∈ A) := mem_filter.mp hq
  have hBpos (q) (hq : q ∈ L) : 0 < B q := by
    rw [hB q (hLP hq)]
    have hq' : (1 : ℚ) < q := by exact_mod_cast (hP q (hLP hq)).1.one_lt
    exact div_pos (by linarith) (by linarith)
  have hm := mersenne_bound B M (fun q hq => (hP q (hLP (hLM q hq).1)).1)
    (fun q hq => by
      have he := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
      change 2^(q+1).factorization 2 * v q = q+1 at he
      rw [(hLM q hq).2, mul_one] at he
      exact ⟨_,he.symm⟩)
    (fun q hq => ⟨hBpos _ (hLM q hq).1, (hB _ (hLP (hLM q hq).1)).le⟩) (by norm_num [B])
  have h3N : 3 ∉ S := by
    intro hz
    exact h3 ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mp hz).2.2)
  have hmod (q) (hq : q ∈ P) : q % 3 = 1 := by
    obtain ⟨hp,hq2,hd,hs⟩ := (hPm q).mp hq
    have hpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩
    have he : n.factorization q = 1 := by
      have hpos := hp.factorization_pos_of_dvd h.2.ne' hd
      have hlt : ¬ 2 ≤ n.factorization q := fun hle =>
        hs ((hS q).mpr ⟨hp,hq2,(hp.pow_dvd_iff_le_factorization h.2.ne').mpr hle⟩)
      omega
    exact (R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none h hS h3).2.2.1 q hpf hq2 he
  have ha := mod_fiber_product h3N (142/585) (by norm_num)
    (fun U hu => tail_charge_budget S U (fun z hz => ((hS z).mp hz).1) hu hR)
    A (fun q hq => by
    have hp := hP q (hLP (hLA q hq).1)
    exact ⟨by have := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2); omega,
      by have := hmod q (hLP (hLA q hq).1); omega,
      (hLA q hq).2, hL q (hLA q hq).1⟩)
  have heqA : (∏ q ∈ A, B q) = ∏ q ∈ A, (((q : ℚ)+1)/((q : ℚ)-1)) :=
    prod_congr rfl (fun q hq => hB q (hLP (hLA q hq).1))
  rw [← heqA] at ha
  have heq : (∏ q ∈ M, B q) * (∏ q ∈ A, B q) = ∏ q ∈ L, B q :=
    prod_filter_mul_prod_filter_not _ _ _
  have hupper := mul_le_mul hm ha (prod_nonneg fun q hq => (hBpos _ (hLA q hq).1).le) (by norm_num [B])
  rw [heq] at hupper
  norm_num [B] at hupper
  have hrz : ∀ z ∈ S.erase 5, 1 / (z : ℚ) ≤ 1/40 := fun z hz =>
    (single_le_sum (f := fun z : ℕ => 1 / (z : ℚ)) (fun i _ => by positivity) hz).trans hR
  have hsquare : ∑ z ∈ S.erase 5, 1/(z : ℚ)^2 ≤ (1/40)^2 := by
    calc _ ≤ ∑ z ∈ S.erase 5, (1/40)*(1/(z : ℚ)) := sum_le_sum fun z hz => by
              rw [show 1/(z : ℚ)^2 = (1/(z : ℚ))*(1/(z : ℚ)) by ring]
              exact mul_le_mul_of_nonneg_right (hrz z hz) (by positivity)
      _ ≤ _ := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left hR (by norm_num)
  have hk := one_sub_sum_mul_prod_le (S.erase 5) (fun z => 1/(z : ℚ)^2) (by intros; positivity)
  have hkprod : 0 ≤ ∏ z ∈ S.erase 5, (1+1/(z : ℚ)^2) := prod_nonneg fun z _ => by positivity
  have hkT : (∏ z ∈ S.erase 5, (1 + 1/(z:ℚ)^2)) ≤ 1600/1599 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsquare) hkprod]
  have hkS : (∏ z ∈ S, (1 + 1/(z:ℚ)^2)) ≤ (26/25) * (1600/1599) := by
    by_cases h5 : 5 ∈ S
    · rw [← mul_prod_erase _ _ h5]
      exact mul_le_mul (by norm_num) hkT hkprod (by norm_num)
    · rw [erase_eq_of_notMem h5] at hkT
      linarith
  have hk' := hratio.trans hkS
  have hm11 : (2 : ℚ)^11 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) (by omega)
  have htwofac : 1+1/(2 : ℚ)^padicValNat 2 n ≤ 2049/2048 := by
    have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2^11) hm11
    simp only [one_div] at *; norm_num at hu; linarith
  have hh := mul_le_mul htwofac hk' (by positivity) (by norm_num)
  have hh' := mul_le_mul hh hupper (prod_nonneg (fun q hq => (hBpos q hq).le)) (by norm_num)
  linarith
end OMA.CuriosaDensity
#print axioms OMA.CuriosaDensity.repeated_mass_three_free
#print axioms OMA.CuriosaDensity.reciprocal_tail_outside_five
