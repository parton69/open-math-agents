import OMAStatements.S_mo_480882
import Mathlib

open Filter Finset Polynomial
open scoped Topology

namespace OMA.S_mo_480882

private noncomputable def denom (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, (1 + a j)

private noncomputable def productPoly (a : ℕ → ℝ) (k : ℕ) : ℂ[X] :=
  ∏ j ∈ range k, (X + C (a j : ℂ))

private noncomputable def termPoly (a : ℕ → ℝ) (k : ℕ) : ℂ[X] :=
  C ((denom a k : ℂ)⁻¹) * productPoly a k

private theorem denom_pos {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    0 < denom a k := by
  exact prod_pos fun i _ => by linarith [ha i]

private theorem denom_mono {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) : Monotone (denom a) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [denom, denom, prod_range_succ]
  exact le_mul_of_one_le_right (denom_pos ha k).le (by linarith [ha k])

private theorem denom_le {a b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hba : ∀ j, b j ≤ a j)
    (k : ℕ) : denom b k ≤ denom a k := by
  exact prod_le_prod (fun i _ => by linarith [hb i]) (fun i _ => by linarith [hba i])

private theorem productPoly_degree (a : ℕ → ℝ) (k : ℕ) : (productPoly a k).natDegree = k := by
  unfold productPoly
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp

private theorem termPoly_degree (a : ℕ → ℝ) (k : ℕ) : (termPoly a k).natDegree ≤ k := by
  unfold termPoly
  calc
    _ ≤ (C ((denom a k : ℂ)⁻¹)).natDegree + (productPoly a k).natDegree := natDegree_mul_le
    _ = k := by simp [productPoly_degree]

private theorem termPoly_coeff (a : ℕ → ℝ) (k : ℕ) :
    (termPoly a k).coeff k = (denom a k : ℂ)⁻¹ := by
  have hm : (productPoly a k).Monic :=
    monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _)
  unfold termPoly
  have H := hm.coeff_natDegree
  rw [productPoly_degree a k] at H
  rw [coeff_C_mul, H, mul_one]

private theorem termPoly_eval (a : ℕ → ℝ) (k : ℕ) (z : ℂ) :
    (termPoly a k).eval z = ∏ j ∈ range k, (z + (a j : ℂ)) / (1 + (a j : ℂ)) := by
  rw [termPoly, Polynomial.eval_mul, eval_C, productPoly, Polynomial.eval_prod]
  simp only [eval_add, eval_X, eval_C, denom, Complex.ofReal_prod, Complex.ofReal_add,
    Complex.ofReal_one, div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib]
  ring

private theorem termPoly_norm {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {B : ℝ}
    (hB : ∀ j, a j ≤ B) (k : ℕ) (z : ℂ) :
    ‖(termPoly a k).eval z‖ ≤ (‖z‖ + B) ^ k / denom a k := by
  rw [termPoly, Polynomial.eval_mul, eval_C, productPoly, Polynomial.eval_prod,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (denom_pos ha k),
    norm_prod, ← div_eq_inv_mul]
  simp only [eval_add, eval_X, eval_C]
  apply div_le_div_of_nonneg_right _ (denom_pos ha k).le
  calc
    ∏ j ∈ range k, ‖z + (a j : ℂ)‖ ≤ ∏ _j ∈ range k, (‖z‖ + B) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro j _
      calc
        ‖z + (a j : ℂ)‖ ≤ ‖z‖ + ‖(a j : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by simpa [abs_of_nonneg (ha j)] using add_le_add_left (hB j) ‖z‖
    _ = _ := by simp

private noncomputable def rootSum (ζ w : ℂ) (m : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∑ j ∈ range (m + 1), ζ ^ j * f (w * ζ ^ j)

private theorem rootSum_pow (m i : ℕ) (ζ w : ℂ) (hζ : IsPrimitiveRoot ζ (m + 1))
    (hi : i ≤ m) : rootSum ζ w m (fun z => z ^ i) =
      if i = m then (m + 1 : ℂ) * w ^ m else 0 := by
  have key (j : ℕ) : ζ ^ j * (w * ζ ^ j) ^ i = w ^ i * (ζ ^ (i + 1)) ^ j := by
    rw [mul_pow]
    calc
      ζ ^ j * (w ^ i * (ζ ^ j) ^ i) = w ^ i * ((ζ ^ j) ^ i * ζ ^ j) := by ring
      _ = _ := by rw [← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm j]
  unfold rootSum
  simp_rw [key, ← mul_sum]
  split_ifs with h
  · subst i
    rw [hζ.pow_eq_one]
    simp [mul_comm]
  · have hnot : ζ ^ (i + 1) ≠ 1 := by
      intro heq
      have hdvd := (hζ.pow_eq_one_iff_dvd (i+1)).mp heq
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdvd
    rw [geom_sum_eq hnot, ← pow_mul, Nat.mul_comm (i + 1), pow_mul, hζ.pow_eq_one]
    simp

private theorem rootSum_poly (m : ℕ) (ζ w : ℂ) (hζ : IsPrimitiveRoot ζ (m + 1))
    (p : ℂ[X]) (hp : p.natDegree ≤ m) :
    rootSum ζ w m p.eval = (m + 1 : ℂ) * w ^ m * p.coeff m := by
  unfold rootSum
  simp only [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp), mul_sum]
  rw [Finset.sum_comm]
  have factor (i : ℕ) :
      (∑ j ∈ range (m + 1), ζ ^ j * (p.coeff i * (w * ζ ^ j) ^ i)) =
        p.coeff i * rootSum ζ w m (fun z => z ^ i) := by
    rw [rootSum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [factor]
  rw [sum_eq_single m]
  · rw [rootSum_pow m m ζ w hζ le_rfl, if_pos rfl]
    ring
  · intro i hi hne
    rw [rootSum_pow m i ζ w hζ (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hi)),
      if_neg hne, mul_zero]
  · simp

private theorem exists_record (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (hpos : ∀ n : ℕ, ∃ k ≥ n, 0 < u k) (n : ℕ) :
    ∃ m ≥ n, 0 < u m ∧ ∀ k ≥ m, u k ≤ u m := by
  obtain ⟨j, hj, hjpos⟩ := hpos n
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hu.eventually_lt_const hjpos)
  let U := max j K
  have hjmem : j ∈ Icc n U := mem_Icc.mpr ⟨hj, le_max_left ..⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image (Icc n U) u ⟨j, hjmem⟩
  have hjm : u j ≤ u m := hmax j hjmem
  refine ⟨m, (mem_Icc.mp hm).1, hjpos.trans_le hjm, ?_⟩
  intro k hk
  by_cases hkU : k ≤ U
  · exact hmax k (mem_Icc.mpr ⟨(mem_Icc.mp hm).1.trans hk, hkU⟩)
  · exact (hK k ((le_max_right j K).trans (le_of_not_ge hkU))).le.trans hjm

private theorem denominator_gap {a b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hba : ∀ j, b j ≤ a j) {i : ℕ} (hi : b i < a i) :
    ∃ η > (0 : ℝ), ∀ m > i,
      η ≤ denom b m * ((denom b m)⁻¹ - (denom a m)⁻¹) := by
  have ha (j) : 0 ≤ a j := (hb j).trans (hba j)
  let η := 1 - (1 + b i) / (1 + a i)
  have hη : 0 < η := sub_pos.mpr ((div_lt_one (by linarith [ha i])).mpr (by linarith))
  refine ⟨η, hη, ?_⟩
  intro m hm
  have H (j) : (1 + b j) / (1 + a j) ≤ 1 :=
    (div_le_one (by linarith [ha j])).mpr (by linarith [hba j])
  have H₀ (j) : 0 ≤ (1 + b j) / (1 + a j) := by
    apply div_nonneg <;> linarith [ha j, hb j]
  have hratio : denom b m / denom a m ≤ (1 + b i) / (1 + a i) := by
    rw [denom, denom, ← prod_div_distrib]
    rw [← mul_prod_erase _ _ (mem_range.mpr hm)]
    have hbnd : (∏ j ∈ (range m).erase i, (1 + b j) / (1 + a j)) ≤ 1 :=
      prod_le_one (fun j _ => H₀ j) (fun j _ => H j)
    exact mul_le_of_le_one_right (H₀ i) hbnd
  have hd : denom b m ≠ 0 := (denom_pos hb m).ne'
  unfold η
  rw [mul_sub, mul_inv_cancel₀ hd, ← div_eq_mul_inv]
  linarith

private theorem series_record {c : ℕ → ℂ} {q C : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hc : ∀ k, ‖c k‖ ≤ C * q ^ ((k : ℝ)^2 / 3))
    (hinf : ∀ n : ℕ, ∃ k ≥ n, c k ≠ 0) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ∃ m ≥ n,
      c m ≠ 0 ∧ ∀ d : ℕ, ‖c (m+d)‖ ≤ ‖c m‖ * (ρ^m)^d := by
  let ρ : ℝ := q ^ (1 / 6 : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hq.1 _
  have hρ' : ρ < 1 := Real.rpow_lt_one hq.1.le hq.2 (by norm_num)
  have hpow (k : ℕ) : q ^ ((k : ℝ)^2 / 3) = ρ ^ (k^2) * ρ ^ (k^2) := by
    calc
      q ^ ((k : ℝ)^2 / 3) = q ^ ((1 / 6 : ℝ) * ((k ^ 2 + k ^ 2 : ℕ) : ℝ)) := by
        congr 1
        push_cast
        ring
      _ = _ := by rw [Real.rpow_mul hq.1.le, Real.rpow_natCast, ← pow_add]
  have hC : 0 ≤ C := by simpa using (norm_nonneg (c 0)).trans (hc 0)
  let u (k : ℕ) := ‖c k‖ / ρ^(k^2)
  have u_nonneg (k) : 0 ≤ u k := div_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)
  have u_le (k) : u k ≤ C * ρ^k := by
    apply (div_le_iff₀ (pow_pos hρ _)).mpr
    have hck := hc k
    rw [hpow k] at hck
    refine hck.trans ?_
    have hkk : k ≤ k^2 := by nlinarith
    have H := pow_le_pow_of_le_one hρ.le hρ'.le hkk
    calc
      C * (ρ ^ (k^2) * ρ ^ (k^2)) ≤ C * (ρ^k * ρ^(k^2)) := by gcongr
      _ = _ := by ring
  have hu : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero u_nonneg u_le
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').const_mul C
  have upos (n : ℕ) : ∃ k ≥ n, 0 < u k := by
    obtain ⟨k, hk, hck⟩ := hinf n
    exact ⟨k, hk, div_pos (norm_pos_iff.mpr hck) (pow_pos hρ _)⟩
  refine ⟨ρ, ⟨hρ, hρ'⟩, ?_⟩
  intro n
  obtain ⟨m, hm, hmpos, hrecord⟩ := exists_record u hu upos n
  have hcm : c m ≠ 0 := by
    intro H
    simp [u, H] at hmpos
  refine ⟨m, hm, hcm, ?_⟩
  intro d
  have hx : (m+d)^2 = m^2 + (m*d + (m*d + d^2)) := by ring
  apply (le_of_mul_le_mul_right ?_ (pow_pos hρ (m^2)))
  have hbase := (div_le_div_iff₀ (pow_pos hρ ((m+d)^2)) (pow_pos hρ (m^2))).mp
    (hrecord (m+d) (by omega))
  refine hbase.trans ?_
  rw [hx, ← pow_mul]
  have H : ρ ^ (m ^ 2 + (m * d + (m * d + d ^ 2))) ≤ ρ ^ (m*d+m^2) :=
    pow_le_pow_of_le_one hρ.le hρ'.le (by omega)
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left H (norm_nonneg _)

private noncomputable def truncPoly (c : ℕ → ℂ) (a : ℕ → ℝ) (N : ℕ) : ℂ[X] :=
  ∑ k ∈ range N, C (c k) * termPoly a k

private theorem truncPoly_eval (c : ℕ → ℂ) (a : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    (truncPoly c a N).eval z = ∑ k ∈ range N, c k * (termPoly a k).eval z := by
  change (evalRingHom z) (∑ k ∈ range N, C (c k) * termPoly a k) = _
  simp [map_sum, map_mul, coe_evalRingHom]

private theorem truncPoly_degree (c : ℕ → ℂ) (a : ℕ → ℝ) (m : ℕ) :
    (truncPoly c a (m + 1)).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  simpa only [natDegree_C, zero_add] using
    (termPoly_degree a k).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

private theorem truncPoly_coeff (c : ℕ → ℂ) (a : ℕ → ℝ) (m : ℕ) :
    (truncPoly c a (m + 1)).coeff m = c m * (denom a m : ℂ)⁻¹ := by
  unfold truncPoly
  rw [finsetSum_coeff, sum_eq_single m]
  · rw [coeff_C_mul, termPoly_coeff]
  · intro k hk hkm
    have H : (termPoly a k).natDegree < m :=
      (termPoly_degree a k).trans_lt (by have := mem_range.mp hk; omega)
    simp [coeff_C_mul, coeff_eq_zero_of_natDegree_lt H]
  · simp

private theorem power_radius (B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    ((m : ℝ) + 1 + B)^m ≤ ((m : ℝ) + 1)^m * Real.exp B := by
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by positivity
  change (R + B)^m ≤ R^m * Real.exp B
  rw [show R + B = R * (1 + B/R) by field_simp, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le _)
  calc
    (1 + B / R)^m ≤ (Real.exp (B / R))^m := by
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp (B / R)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have H : (m : ℝ) / R ≤ 1 := (div_le_one hR).mpr (by dsimp [R]; linarith)
      calc
        (m : ℝ) * (B / R) = B * ((m : ℝ) / R) := by ring
        _ ≤ B := by simpa using mul_le_mul_of_nonneg_left H hB

private theorem tail_norm {c : ℕ → ℂ} {a b : ℕ → ℝ} {B R ρ : ℝ} {m : ℕ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hB : ∀ j, a j ≤ B)
    (hd : ∀ j, b j ≤ a j) (hR : 0 < R) (hBn : 0 ≤ B) (hρ : 0 < ρ)
    (hrec : ∀ d : ℕ, ‖c (m + d)‖ ≤ ‖c m‖ * (ρ^m)^d)
    (hx : (R+B)*ρ^m < 1) {z : ℂ} (hz : ‖z‖ = R) :
    let x := (R+B)*ρ^m
    let L := ‖c m‖ * (R+B)^m / denom b m
    Summable (fun ℓ : ℕ => c (ℓ + (m+1)) * (termPoly a (ℓ + (m+1))).eval z) ∧
      ‖∑' ℓ : ℕ, c (ℓ + (m+1)) * (termPoly a (ℓ + (m+1))).eval z‖ ≤
        L * x / (1 - x) := by
  let x := (R+B)*ρ^m
  let L := ‖c m‖ * (R+B)^m / denom b m
  change Summable _ ∧ ‖_‖ ≤ L * x / (1-x)
  have hx0 : 0 ≤ x := by positivity
  have hx' : x < 1 := hx
  have hbpos := denom_pos hb m
  have H (ℓ : ℕ) : ‖c (ℓ+(m+1)) * (termPoly a (ℓ+(m+1))).eval z‖ ≤ L*x^(ℓ+1) := by
    have hk : ℓ+(m+1) = m+(ℓ+1) := by omega
    rw [hk, norm_mul]
    have hdenom : denom b m ≤ denom a (m+(ℓ+1)) :=
      ((denom_mono hb) (by omega : m ≤ m+(ℓ+1))).trans (denom_le hb hd _)
    calc
      _ ≤ ‖c m‖ * (ρ^m)^(ℓ+1) * ((R+B)^(m+(ℓ+1)) / denom b m) := by
        apply mul_le_mul (hrec (ℓ+1)) _ (norm_nonneg _) (by positivity)
        refine (termPoly_norm ha hB _ z).trans ?_
        rw [hz]
        exact div_le_div_of_nonneg_left (by positivity) hbpos hdenom
      _ = L*x^(ℓ+1) := by dsimp [L, x]; rw [pow_add, mul_pow]; ring
  have hsum : HasSum (fun ℓ : ℕ => L*x^(ℓ+1)) (L*x/(1-x)) := by
    have Hfun : (fun ℓ : ℕ => L*x^(ℓ+1)) = fun ℓ => (L*x)*x^ℓ := by
      funext ℓ
      rw [pow_succ]
      ring
    rw [Hfun, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hx0 hx').mul_left (L*x)
  exact ⟨Summable.of_norm_bounded hsum.summable H, tsum_of_norm_bounded hsum H⟩

private theorem trunc_tsum {c : ℕ → ℂ} {a : ℕ → ℝ} {m : ℕ} {z : ℂ}
    (hs : Summable (fun ℓ : ℕ => c (ℓ + (m+1)) * (termPoly a (ℓ + (m+1))).eval z)) :
    expansion c a z = (truncPoly c a (m+1)).eval z +
      ∑' ℓ : ℕ, c (ℓ + (m+1)) * (termPoly a (ℓ + (m+1))).eval z := by
  have H : Summable (fun k : ℕ => c k * (termPoly a k).eval z) :=
    (summable_nat_add_iff (m+1)).mp hs
  simp only [expansion, ← termPoly_eval, truncPoly_eval]
  exact (H.sum_add_tsum_nat_add (m+1)).symm

private theorem uniqueness (q C : ℝ) (hq : q ∈ Set.Ioo 0 1) (c : ℕ → ℂ)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * q ^ ((k : ℝ) ^ 2 / 3))
    (a b : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hma : Monotone a) (hlim : ∃ A : ℝ, Tendsto a atTop (𝓝 A))
    (hba : ∀ k, b k ≤ a k) (heq : ∀ z : ℂ, expansion c a z = expansion c b z) :
    (∃ p : Polynomial ℂ, ∀ z : ℂ, expansion c a z = p.eval z) ∨ ∀ k, a k = b k := by
  by_cases hab : ∀ k, a k = b k
  · exact Or.inr hab
  left
  by_cases hfin : ∃ N : ℕ, ∀ k ≥ N, c k = 0
  · obtain ⟨N, hN⟩ := hfin
    refine ⟨truncPoly c a N, fun z => ?_⟩
    rw [truncPoly_eval, expansion]
    simp_rw [termPoly_eval]
    apply tsum_eq_sum
    intro k hk
    rw [hN k (by simpa using hk), zero_mul]
  exfalso
  push Not at hfin hab
  obtain ⟨i, hi⟩ := hab
  obtain ⟨η, hη, hgap⟩ := denominator_gap hb hba (lt_of_le_of_ne (hba i) (Ne.symm hi))
  obtain ⟨B, hB⟩ := hlim
  have haB (j : ℕ) : a j ≤ B :=
    ge_of_tendsto hB ((eventually_ge_atTop j).mono fun _ h => hma h)
  have hbB (j : ℕ) : b j ≤ B := (hba j).trans (haB j)
  have hBn : 0 ≤ B := (ha 0).trans (haB 0)
  obtain ⟨ρ, hρ, hrec⟩ := series_record hq hc hfin
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1 + B)*ρ^n) atTop (𝓝 0) := by
    have H := (tendsto_self_mul_const_pow_of_lt_one hρ.1.le hρ.2).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul (1+B))
    simpa [add_mul, add_assoc] using H
  have hE := Real.exp_pos B
  have hη' : 0 < min (1/2 : ℝ) (η/(4*Real.exp B)) := lt_min (by norm_num) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (htend.eventually_lt_const hη')
  obtain ⟨m, hm, hcm, hmrec⟩ := hrec (max L (i+1))
  have hmi : i < m := (Nat.lt_succ_self i).trans_le ((le_max_right L (i+1)).trans hm)
  let R : ℝ := (m : ℝ) + 1
  let x : ℝ := (R+B)*ρ^m
  have hR : 0 < R := by positivity
  have hx0 : 0 ≤ x := mul_nonneg (add_nonneg hR.le hBn) (pow_nonneg hρ.1.le _)
  have hx := hL m ((le_max_left L (i+1)).trans hm)
  change x < min (1/2 : ℝ) (η/(4*Real.exp B)) at hx
  have hxhalf : x < 1 / 2 := hx.trans_le (min_le_left _ _)
  have hxlt : x < 1 := by linarith
  have hxη : x < η/(4*Real.exp B) := hx.trans_le (min_le_right _ _)
  have hcut : 2*Real.exp B*x/(1-x) < η := by
    apply (div_lt_iff₀ (by linarith : 0 < 1-x)).mpr
    have H := (lt_div_iff₀ (show 0 < 4*Real.exp B by positivity)).mp hxη
    have H' := mul_pos hη (show 0 < 1/2-x by linarith)
    nlinarith only [H, H']
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(m+1) : ℂ))
  have hζ : IsPrimitiveRoot ζ (m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  let p := truncPoly c b (m+1) - truncPoly c a (m+1)
  have hp : p.natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le (truncPoly_degree c b m) (truncPoly_degree c a m))
  let Db := denom b m
  let Da := denom a m
  have hDb : 0 < Db := denom_pos hb m
  have hDa : 0 < Da := denom_pos ha m
  have hDBA : Db ≤ Da := denom_le hb hba m
  let D := Db⁻¹ - Da⁻¹
  have hD : 0 ≤ D := sub_nonneg.mpr (by
    simpa [one_div] using one_div_le_one_div_of_le hDb hDBA)
  have hgap' : η / Db ≤ D := (div_le_iff₀ hDb).mpr (by
    simpa [Db, Da, D, mul_comm] using hgap m hmi)
  have hpcoeff : p.coeff m = c m * (D : ℂ) := by
    simp only [p, coeff_sub, truncPoly_coeff, D, Complex.ofReal_sub, Complex.ofReal_inv, Db, Da]
    ring
  let u := rootSum ζ (R : ℂ) m p.eval
  have hunorm : ‖u‖ = R * R^m * ‖c m‖ * D := by
    dsimp [u]
    rw [rootSum_poly m ζ (R : ℂ) hζ p hp, hpcoeff]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      abs_of_nonneg hD]
    have hcast : ‖(m + 1 : ℂ)‖ = R := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
      simp [R]
    rw [hcast]
    ring
  let E := ‖c m‖ * (R+B)^m / Db * x / (1-x)
  have heval (j : ℕ) : ‖p.eval ((R : ℂ)*ζ^j)‖ ≤ 2*E := by
    let z := (R : ℂ)*ζ^j
    have hz : ‖z‖ = R := by simp [z, norm_pow, hζnorm, abs_of_pos hR]
    obtain ⟨sa, hea⟩ := tail_norm ha hb haB hba hR hBn hρ.1 hmrec hxlt hz
    obtain ⟨sb, heb⟩ := tail_norm hb hb hbB (fun _ => le_rfl) hR hBn hρ.1 hmrec hxlt hz
    have H := heq z
    rw [trunc_tsum sa, trunc_tsum sb] at H
    have hpz : p.eval z =
        (∑' ℓ : ℕ, c (ℓ + (m+1)) * (termPoly a (ℓ + (m+1))).eval z) -
        ∑' ℓ : ℕ, c (ℓ + (m+1)) * (termPoly b (ℓ + (m+1))).eval z := by
      dsimp [p]
      rw [eval_sub]
      linear_combination -H
    change ‖p.eval z‖ ≤ 2*E
    rw [hpz]
    exact (norm_sub_le _ _).trans (by change _ ≤ 2*E; linarith [hea, heb])
  have hupper : ‖u‖ ≤ R * (2*E) := by
    unfold u rootSum
    calc
      _ ≤ ∑ j ∈ range (m+1), ‖ζ^j * p.eval ((R : ℂ)*ζ^j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (m+1), 2*E := by
        refine sum_le_sum fun j _ => ?_
        simpa [norm_mul, norm_pow, hζnorm] using heval j
      _ = _ := by simp [R, add_mul, nsmul_eq_mul]
  let W := R * R^m * ‖c m‖ / Db
  have hW : 0 < W := by positivity
  have hlow : W*η ≤ ‖u‖ := by
    rw [hunorm, show W*η = R*R^m*‖c m‖*(η/Db) by dsimp [W]; ring]
    exact mul_le_mul_of_nonneg_left hgap' (by positivity)
  have hhigh : R*(2*E) ≤ W*(2*Real.exp B*x/(1-x)) := by
    dsimp [W, E]
    have HH : (R+B)^m ≤ R^m * Real.exp B := power_radius B hBn m
    calc
      _ ≤ R*(2*(‖c m‖ * (R^m * Real.exp B) / Db * x / (1-x))) := by
        gcongr
      _ = _ := by ring
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hcut hW)) (hlow.trans (hupper.trans hhigh))

end OMA.S_mo_480882

open OMA.S_mo_480882

theorem OMA.solution : type_of% @OMA.S_mo_480882.main := by
  intro q C hq c hc a b ha hb hma _ hlim _ hba heq
  exact uniqueness q C hq c hc a b ha hb hma hlim hba heq
