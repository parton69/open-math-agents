import OMAStatements.S_mo_444467
import Mathlib

open Filter MeasureTheory Set
open scoped FourierTransform Topology

/-!
The proof uses positive finite mixtures to construct two approximations.
First the power exponential density with shape at most two is approximated by
Gaussian mixtures, so its characteristic function is convex in squared frequency.
Then a smaller shape is approximated by rescalings of the larger one. Normalizing
the weights and using the second moment makes Jensen give the claimed comparison.

For the finite mixture construction we use the binomial series of
`1 - (1 - z) ^ p`. Its positive coefficients, followed by another positive
exponential series, give finite sums of decaying exponentials. A vanishing
linear term bounds their tails uniformly for dominated convergence.
-/

namespace OMA.PowerExponential

private noncomputable def scale (p : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma (1 / p) / Real.Gamma (3 / p))

private theorem scale_pos {p : ℝ} (hp : 0 < p) : 0 < scale p :=
  Real.sqrt_pos.2 (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by positivity)))

private theorem scale_sq {p : ℝ} (hp : 0 < p) :
    scale p ^ 2 = Real.Gamma (1 / p) / Real.Gamma (3 / p) :=
  Real.sq_sqrt (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (Real.Gamma_pos_of_pos (by positivity)).le)

private noncomputable def kernel (p s x : ℝ) : ℝ := Real.exp (- (|x| / s) ^ p)

private noncomputable def height (p : ℝ) : ℝ := p / (2 * scale p * Real.Gamma (1 / p))

private theorem height_pos {p : ℝ} (hp : 0 < p) : 0 < height p := by
  have := scale_pos hp
  have := Real.Gamma_pos_of_pos (show 0 < 1 / p by positivity)
  unfold height
  positivity

private theorem density_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    OMA.S_mo_444467.density p x = height p * kernel p (scale p) x := by
  have h₁ : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (by positivity)
  have h₃ : 0 < Real.Gamma (3 / p) := Real.Gamma_pos_of_pos (by positivity)
  have hs : 0 < scale p := scale_pos hp
  have hc : p / 2 * (Real.sqrt (Real.Gamma (3 / p)) / Real.Gamma (1 / p) ^ (3 / 2 : ℝ)) =
      height p := by
    have hscale : scale p = Real.sqrt (Real.Gamma (1 / p)) / Real.sqrt (Real.Gamma (3 / p)) :=
      Real.sqrt_div h₁.le _
    have hpow : Real.Gamma (1 / p) ^ (3 / 2 : ℝ) =
        Real.Gamma (1 / p) * Real.sqrt (Real.Gamma (1 / p)) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h₁, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [height, hscale, hpow]
    have hs₁ := Real.sqrt_pos.2 h₁
    have hs₃ := Real.sqrt_pos.2 h₃
    field_simp
  have hpow : scale p ^ p = (Real.Gamma (1 / p) / Real.Gamma (3 / p)) ^ (p / 2) := by
    unfold scale
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring]
  simp only [OMA.S_mo_444467.density, hc, kernel, Real.div_rpow (abs_nonneg x) hs.le, hpow,
    neg_div]

private theorem moment_half_eq {p s q : ℝ} (hp : 0 < p) (hs : 0 < s) (hq : -1 < q) :
    (∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-(x / s) ^ p)) =
      s ^ (q + 1) / p * Real.Gamma ((q + 1) / p) := by
  have habs : ∀ x ∈ Ioi (0 : ℝ), x ^ q * Real.exp (-(x / s) ^ p) =
      s ^ q * ((s⁻¹ * x) ^ q * Real.exp (-(s⁻¹ * x) ^ p)) := by
    intro x hx
    have hx' : 0 ≤ x := hx.le
    have hh : x / s = s⁻¹ * x := by rw [div_eq_mul_inv, mul_comm]
    have hq' : (s⁻¹ * x) ^ q = (s ^ q)⁻¹ * x ^ q := by
      rw [Real.mul_rpow (inv_nonneg.2 hs.le) hx', Real.inv_rpow hs.le]
    rw [hh, hq', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs q).ne', one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi habs, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => x ^ q * Real.exp (-x ^ p)) 0 (inv_pos.mpr hs),
    mul_zero, smul_eq_mul, inv_inv, integral_rpow_mul_exp_neg_rpow hp hq,
    Real.rpow_add hs, Real.rpow_one]
  ring

private theorem moment_eq {p s q : ℝ} (hp : 0 < p) (hs : 0 < s) (hq : -1 < q) :
    (∫ x : ℝ, |x| ^ q * kernel p s x) =
      2 * (s ^ (q + 1) / p * Real.Gamma ((q + 1) / p)) := by
  unfold kernel
  rw [integral_comp_abs (f := fun x => x ^ q * Real.exp (-(x / s) ^ p)),
    moment_half_eq hp hs hq]

private theorem density_mass {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ, OMA.S_mo_444467.density p x) = 1 := by
  simp_rw [density_eq hp]
  have h := moment_eq (q := 0) hp (scale_pos hp) (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_one] at h
  rw [integral_const_mul, h, height]
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 / p by positivity)
  field_simp [hp.ne', (scale_pos hp).ne', hG.ne']

private theorem density_second_moment {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ, x ^ 2 * OMA.S_mo_444467.density p x) = 1 := by
  simp_rw [density_eq hp, mul_left_comm _ (height p), integral_const_mul]
  have h : (∫ x : ℝ, x ^ 2 * kernel p (scale p) x) =
      2 * (scale p ^ 3 / p * Real.Gamma (3 / p)) := by
    simpa only [Real.rpow_two, sq_abs, show (2 + 1 : ℝ) = 3 by norm_num,
      show scale p ^ (3 : ℝ) = scale p ^ (3 : ℕ) by exact Real.rpow_natCast _ 3] using
        moment_eq (q := 2) hp (scale_pos hp) (by norm_num)
  rw [h, height, pow_succ (scale p) 2, scale_sq hp]
  have h₁ := Real.Gamma_pos_of_pos (show 0 < 1 / p by positivity)
  have h₃ := Real.Gamma_pos_of_pos (show 0 < 3 / p by positivity)
  field_simp [hp.ne', (scale_pos hp).ne', h₁.ne', h₃.ne']

private noncomputable def coefficient (p : ℝ) (n : ℕ) : ℝ :=
  -Ring.choose p (n + 1) * (-1) ^ (n + 1)

private theorem choose_rec (p : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.choose p (n + 1) = Ring.choose p n * (p - n) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose p (n + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, nsmul_eq_mul, mul_one,
    Ring.descPochhammer_eq_factorial_smul_choose, Nat.factorial_succ] at h
  simp only [nsmul_eq_mul] at h
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  apply mul_left_cancel₀ hfac.ne'
  calc
    (n.factorial : ℝ) * ((n + 1 : ℝ) * Ring.choose p (n + 1)) =
        ((n + 1 : ℝ) * n.factorial) * Ring.choose p (n + 1) := by ring
    _ = (n.factorial * Ring.choose p n) * (p - n) := by simpa [Nat.cast_mul] using h.symm
    _ = n.factorial * (Ring.choose p n * (p - n)) := by ring

private theorem coefficient_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ coefficient p n := by
  induction n with
  | zero => simpa [coefficient] using hp
  | succ n ih =>
    have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    apply (nonneg_of_mul_nonneg_right · h)
    have heq : ((n : ℝ) + 2) * coefficient p (n + 1) = coefficient p n * ((n : ℝ) + 1 - p) := by
      simp only [coefficient, pow_succ (-1 : ℝ) (n + 1)]
      have hrec : ((n : ℝ) + 2) * Ring.choose p (n + 1 + 1) =
          Ring.choose p (n + 1) * (p - ((n : ℝ) + 1)) := by
        convert choose_rec p (n + 1) using 1 <;> push_cast <;> ring
      linear_combination (-(-1 : ℝ) ^ (n + 1) * (-1)) * hrec
    rw [heq]
    have hn : (0 : ℝ) ≤ n := by positivity
    exact mul_nonneg ih (by linarith)

private theorem coefficient_sum (p : ℝ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun n => coefficient p n * z ^ (n + 1)) (1 - (1 - z) ^ p) := by
  have hb : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg hz]
    exact ENNReal.ofReal_lt_one.mpr hz1
  have h : HasSum (fun n : ℕ => (-z) ^ n * Ring.choose p n) ((1 - z) ^ p) := by
    simpa [binomialSeries, sub_eq_add_neg] using
      (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := p)).hasSum hb
  have htail := (hasSum_nat_add_iff' 1).2 h
  have hneg := htail.neg
  have hv : -((1 - z) ^ p - ∑ i ∈ Finset.range 1, (-z) ^ i * Ring.choose p i) =
      1 - (1 - z) ^ p := by simp
  rw [hv] at hneg
  have heq : (fun n : ℕ => -((-z) ^ (n + 1) * Ring.choose p (n + 1))) =
      (fun n : ℕ => coefficient p n * z ^ (n + 1)) := by
    funext n
    simp only [coefficient]
    rw [show -z = (-1 : ℝ) * z by ring, mul_pow]
    ring
  rwa [heq] at hneg

private noncomputable def grid (n : ℕ) : ℝ := n + 1

private theorem grid_pos (n : ℕ) : 0 < grid n := by unfold grid; positivity

private theorem tendsto_grid : Tendsto grid atTop atTop := by
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private noncomputable def sample (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (- (u + (grid n)⁻¹) / grid n)

private theorem sample_lt_one (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : sample n u < 1 := by
  unfold sample
  have := grid_pos n
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos_of_nonneg_of_pos hu (inv_pos.mpr this))) this

private noncomputable def dampedKernel (p : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (- (grid n * (1 - sample n u)) ^ p - u * grid n ^ (p - 1))

private theorem one_sub_exp_neg_lower {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have he : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hi : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) he
  have ht : (1 + t)⁻¹ ≤ 1 - t / 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 + t)).mpr
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  linarith

private theorem dampedKernel_bound {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) {u : ℝ}
    (hu : 0 ≤ u) : dampedKernel p n u ≤ Real.exp (-u ^ p / 2) := by
  have hn := grid_pos n
  have hs : sample n u ≤ Real.exp (-(u / grid n)) := by
    rw [sample, Real.exp_le_exp, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.2 hn.le)) hn.le)
  have hd : 0 ≤ u * grid n ^ (p - 1) := mul_nonneg hu (Real.rpow_nonneg hn.le _)
  have hbase : 0 ≤ grid n * (1 - sample n u) :=
    mul_nonneg hn.le (sub_nonneg.2 (sample_lt_one n hu).le)
  rw [dampedKernel, Real.exp_le_exp]
  rcases le_or_gt u (grid n) with h | h
  · have huₙ : u / grid n ≤ 1 := (div_le_one hn).2 h
    have hhalf : u / 2 ≤ grid n * (1 - sample n u) := by
      have h' := (one_sub_exp_neg_lower (div_nonneg hu hn.le) huₙ).trans (sub_le_sub_left hs 1)
      calc
        u / 2 = grid n * (u / grid n / 2) := by field_simp [hn.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h' hn.le
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ u / 2) hhalf hp.le
    rw [Real.div_rpow hu (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have htwo : (2 : ℝ) ^ p ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1
    have hcomp : u ^ p / 2 ≤ u ^ p / (2 : ℝ) ^ p :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hu _) (by positivity) htwo
    linarith [hcomp.trans hpow]
  · have hcomp : u ^ p ≤ u * grid n ^ (p - 1) := by
      have hl := Real.rpow_le_rpow_of_nonpos hn h.le (sub_nonpos.2 hp1)
      have hu' : 0 < u := hn.trans h
      calc
        u ^ p = u ^ (1 + (p - 1)) := by ring_nf
        _ = u * u ^ (p - 1) := by rw [Real.rpow_add hu', Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hu
    linarith [Real.rpow_nonneg hbase p, Real.rpow_nonneg hu p]

private theorem dampedKernel_tendsto {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => dampedKernel p n u) atTop (𝓝 (Real.exp (-u ^ p))) := by
  let v (n : ℕ) := (u + (grid n)⁻¹) / grid n
  have hid : Tendsto (fun n => (grid n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_grid
  have ha : Tendsto (fun n => u + (grid n)⁻¹) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.add hid
  have hvpos (n : ℕ) : 0 < v n :=
    div_pos (add_pos_of_nonneg_of_pos hu (inv_pos.mpr (grid_pos n))) (grid_pos n)
  have hv : Tendsto v atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun n => ?_)⟩
    · simpa [v, div_eq_mul_inv] using ha.mul hid
    · exact (hvpos n).ne'
  have hd : HasDerivAt (fun v : ℝ => 1 - Real.exp (-v)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub (1 : ℝ)
  have hquot : Tendsto (fun v : ℝ => (1 - Real.exp (-v)) / v) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero
  have hb : Tendsto (fun n => grid n * (1 - sample n u)) atTop (𝓝 u) := by
    have ht := ha.mul (hquot.comp hv)
    rw [mul_one] at ht
    refine ht.congr fun n => ?_
    change (u + (grid n)⁻¹) * ((1 - Real.exp (-v n)) / v n) =
      grid n * (1 - sample n u)
    have hvEq : sample n u = Real.exp (-(v n)) := by dsimp only [sample, v]; rw [neg_div]
    rw [hvEq]
    have hvMul : grid n * v n = u + (grid n)⁻¹ := by
      simp [v, mul_div_cancel₀, (grid_pos n).ne']
    rw [← hvMul]
    field_simp [(hvpos n).ne']
  have hb' : Tendsto (fun n => (grid n * (1 - sample n u)) ^ p) atTop (𝓝 (u ^ p)) :=
    ((Real.continuous_rpow_const (by exact hp.le)).continuousAt.tendsto).comp hb
  have hdrift : Tendsto (fun n => grid n ^ (p - 1)) atTop (𝓝 0) := by
    simpa [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).comp tendsto_grid
  have h := hb'.neg.sub (tendsto_const_nhds.mul hdrift :
    Tendsto (fun n => u * grid n ^ (p - 1)) atTop (𝓝 (u * 0)))
  simpa [dampedKernel, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h

private theorem uniform_partial_sum {a : ℕ → ℝ → ℝ} {S : ℝ → ℝ}
    (hs : ∀ u, 0 ≤ u → HasSum (fun k => a k u) (S u))
    (ha : ∀ k u, 0 ≤ u → 0 ≤ a k u)
    (hmax : ∀ k u, 0 ≤ u → a k u ≤ a k 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ u, 0 ≤ u →
      0 ≤ S u - ∑ k ∈ Finset.range N, a k u ∧ S u - ∑ k ∈ Finset.range N, a k u < ε := by
  have h := (hs 0 le_rfl).tendsto_sum_nat
  have hf : ∀ᶠ n in atTop, S 0 - (∑ k ∈ Finset.range n, a k 0) < ε := by
    have h' : Tendsto (fun n => S 0 - (∑ k ∈ Finset.range n, a k 0)) atTop (𝓝 (S 0 - S 0)) :=
      tendsto_const_nhds.sub h
    rw [sub_self] at h'
    exact h'.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨N, fun u hu => ?_⟩
  have htail (u : ℝ) (hu : 0 ≤ u) := (hasSum_nat_add_iff' N).2 (hs u hu)
  rw [← (htail u hu).tsum_eq]
  refine ⟨tsum_nonneg (fun k => ha _ u hu), ?_⟩
  have hle := (htail u hu).summable.tsum_le_tsum (fun k => hmax (k + N) u hu) (htail 0 le_rfl).summable
  exact hle.trans_lt (by rw [(htail 0 le_rfl).tsum_eq]; exact hN N le_rfl)

private def ExpSum (lower : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w r : ι → ℝ),
    (∀ i ∈ s, 0 ≤ w i) ∧ (∀ i ∈ s, lower ≤ r i) ∧
    ∀ x, f x = ∑ i ∈ s, w i * Real.exp (-(r i * x))

private theorem expSum_single {w r lower : ℝ} (hw : 0 ≤ w) (hr : lower ≤ r) :
    ExpSum lower (fun x => w * Real.exp (-(r * x))) := by
  refine ⟨Unit, {()}, fun _ => w, fun _ => r, fun _ _ => hw, fun _ _ => hr, fun x => ?_⟩
  simp

private theorem ExpSum.add {l : ℝ} {f g : ℝ → ℝ} (hf : ExpSum l f) (hg : ExpSum l g) :
    ExpSum l (fun x => f x + g x) := by
  obtain ⟨ι, s, w, r, hw, hr, h⟩ := hf
  obtain ⟨κ, t, v, q, hv, hq, k⟩ := hg
  refine ⟨ι ⊕ κ, s.disjSum t, Sum.elim w v, Sum.elim r q, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | inl i => exact hw i (Finset.inl_mem_disjSum.1 hj)
    | inr i => exact hv i (Finset.inr_mem_disjSum.1 hj)
  · intro j hj
    cases j with
    | inl i => exact hr i (Finset.inl_mem_disjSum.1 hj)
    | inr i => exact hq i (Finset.inr_mem_disjSum.1 hj)
  · intro x
    simp [h x, k x, Finset.sum_disjSum]

private theorem ExpSum.mul {l m : ℝ} {f g : ℝ → ℝ} (hf : ExpSum l f) (hg : ExpSum m g) :
    ExpSum (l + m) (fun x => f x * g x) := by
  obtain ⟨ι, s, w, r, hw, hr, h⟩ := hf
  obtain ⟨κ, t, v, q, hv, hq, k⟩ := hg
  refine ⟨ι × κ, s ×ˢ t, fun i => w i.1 * v i.2, fun i => r i.1 + q i.2, ?_, ?_, ?_⟩
  · intro i hi
    have h := Finset.mem_product.1 hi
    exact mul_nonneg (hw _ h.1) (hv _ h.2)
  · intro i hi
    have h := Finset.mem_product.1 hi
    exact add_le_add (hr _ h.1) (hq _ h.2)
  · intro x
    dsimp only
    rw [h x, k x, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show -((r i + q j) * x) = -(r i * x) + -(q j * x) by ring, Real.exp_add]
    ring

private theorem ExpSum.const_mul {l c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hf : ExpSum l f) :
    ExpSum l (fun x => c * f x) := by
  obtain ⟨ι, s, w, r, hw, hr, h⟩ := hf
  refine ⟨ι, s, fun i => c * w i, r, fun i hi => mul_nonneg hc (hw i hi), hr, fun x => ?_⟩
  dsimp only
  rw [h x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem ExpSum.pow {f : ℝ → ℝ} (hf : ExpSum 0 f) (k : ℕ) :
    ExpSum 0 (fun x => f x ^ k) := by
  induction k with
  | zero =>
    simpa using (expSum_single (w := 1) (r := 0) (lower := 0) zero_le_one le_rfl)
  | succ k ih => simpa [pow_succ] using ih.mul hf

private theorem expSum_finset {ι : Type} {a : ι → ℝ → ℝ} (s : Finset ι)
    (ha : ∀ i ∈ s, ExpSum 0 (a i)) : ExpSum 0 (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (expSum_single (w := 0) (r := 0) (lower := 0) le_rfl le_rfl)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (ha i (Finset.mem_insert_self i s)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

private theorem exp_sub_exp_le {a b C : ℝ} (hba : b ≤ a) (haC : a ≤ C) :
    Real.exp a - Real.exp b ≤ Real.exp C * (a - b) := by
  have h : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
  calc
    Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show a + (b - a) = b by ring]
    _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left h (Real.exp_nonneg a)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr haC) (sub_nonneg.mpr hba)

private theorem sample_shift (n : ℕ) (u : ℝ) :
    sample n u = sample n 0 * Real.exp (-(grid n)⁻¹ * u) := by
  unfold sample
  rw [← Real.exp_add]
  congr 1
  ring

private theorem dampedKernel_approx {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ExpSum (grid n ^ (p - 1)) f ∧
      ∀ u, 0 ≤ u → 0 ≤ dampedKernel p n u - f u ∧ dampedKernel p n u - f u < ε := by
  let B := grid n ^ p
  let a := grid n ^ (p - 1)
  let g (u : ℝ) := 1 - (1 - sample n u) ^ p
  let c (k : ℕ) (u : ℝ) := coefficient p k * sample n u ^ (k + 1)
  have hn := grid_pos n
  have hB : 0 < B := Real.rpow_pos_of_pos hn _
  have ha : 0 < a := Real.rpow_pos_of_pos hn _
  have hz (u : ℝ) : 0 < sample n u := Real.exp_pos _
  have hsample (u : ℝ) (hu : 0 ≤ u) : sample n u ≤ sample n 0 := by
    have h : Real.exp (-(grid n)⁻¹ * u) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hn.le)) hu)
    rw [sample_shift]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hz 0).le
  have hc (k : ℕ) (u : ℝ) : 0 ≤ c k u :=
    mul_nonneg (coefficient_nonneg hp.le hp1 k) (pow_nonneg (hz u).le _)
  have hmax (k : ℕ) (u : ℝ) (hu : 0 ≤ u) : c k u ≤ c k 0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz u).le (hsample u hu) _) (coefficient_nonneg hp.le hp1 k)
  obtain ⟨K, hK⟩ := uniform_partial_sum (a := c) (S := g)
    (fun u hu => coefficient_sum p (hz u).le (sample_lt_one n hu)) (fun k u _ => hc k u) hmax
    (ε := ε / (2 * B * Real.exp B)) (by positivity)
  let C (u : ℝ) := B * ∑ k ∈ Finset.range K, c k u
  have hC (u : ℝ) : 0 ≤ C u := mul_nonneg hB.le (Finset.sum_nonneg fun k _ => hc k u)
  have hCmax (u : ℝ) (hu : 0 ≤ u) : C u ≤ C 0 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hmax k u hu) hB.le
  have hCB (u : ℝ) (hu : 0 ≤ u) : C u ≤ B * g u :=
    mul_le_mul_of_nonneg_left (sub_nonneg.mp (hK u hu).1) hB.le
  have hg (u : ℝ) (hu : 0 ≤ u) : B * g u ≤ B := by
    have hg : g u ≤ 1 := sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (sample_lt_one n hu).le) p)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hg hB.le
  let term (j : ℕ) (u : ℝ) := C u ^ j / (j.factorial : ℝ)
  have hs (u : ℝ) : HasSum (fun j => term j u) (Real.exp (C u)) := by
    simpa [term, Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (C u))
  obtain ⟨J, hJ⟩ := uniform_partial_sum (a := term) (S := fun u => Real.exp (C u)) (fun u _ => hs u)
    (fun j u _ => div_nonneg (pow_nonneg (hC u) _) (by positivity))
    (fun j u hu => div_le_div_of_nonneg_right (pow_le_pow_left₀ (hC u) (hCmax u hu) _) (by positivity))
    (ε := ε / 2) (by positivity)
  let f (u : ℝ) := Real.exp (-(a * u)) *
    (Real.exp (-B) * ∑ j ∈ Finset.range J, term j u)
  have hCs : ExpSum 0 C := by
    apply ExpSum.const_mul hB.le
    apply expSum_finset
    intro k _
    have hr : 0 ≤ (grid n)⁻¹ * (k + 1 : ℝ) := by positivity
    have hw : 0 ≤ coefficient p k * sample n 0 ^ (k + 1) := hc k 0
    have heq : c k = fun u => (coefficient p k * sample n 0 ^ (k + 1)) *
        Real.exp (-(((grid n)⁻¹ * (k + 1 : ℝ)) * u)) := by
      funext u
      unfold c
      rw [sample_shift, mul_pow, ← Real.exp_nat_mul (-(grid n)⁻¹ * u) (k + 1)]
      rw [show (↑(k + 1) : ℝ) * (-(grid n)⁻¹ * u) = -(((grid n)⁻¹ * (k + 1 : ℝ)) * u) by push_cast; ring]
      ring
    rw [heq]
    exact expSum_single hw hr
  have hfs : ExpSum a f := by
    have he : ExpSum a (fun u => Real.exp (-(a * u))) := by
      simpa using (expSum_single (w := 1) (r := a) (lower := a) zero_le_one le_rfl)
    have hsum : ExpSum 0 (fun u => ∑ j ∈ Finset.range J, term j u) := by
      apply expSum_finset
      intro j _
      have h := (hCs.pow j).const_mul (c := (j.factorial : ℝ)⁻¹) (by positivity)
      simpa only [term, div_eq_mul_inv, mul_comm] using h
    simpa only [add_zero] using he.mul (hsum.const_mul (Real.exp_nonneg (-B)))
  refine ⟨f, hfs, fun u hu => ?_⟩
  have heq : dampedKernel p n u = Real.exp (-(a * u)) * (Real.exp (-B) * Real.exp (B * g u)) := by
    rw [dampedKernel, ← Real.exp_add, ← Real.exp_add,
      Real.mul_rpow hn.le (sub_nonneg.mpr (sample_lt_one n hu).le)]
    congr 1
    dsimp [a, B, g]
    ring
  have hsmall : Real.exp (B * g u) - Real.exp (C u) < ε / 2 := by
    have hle := exp_sub_exp_le (hCB u hu) (hg u hu)
    have hh : B * g u - C u < ε / (2 * Real.exp B) := by
      unfold C
      rw [← mul_sub]
      apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp B)).2
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * B * Real.exp B)).1 (hK u hu).2
      simpa only [mul_left_comm, mul_assoc, mul_comm] using h
    calc
      _ ≤ Real.exp B * (B * g u - C u) := hle
      _ < Real.exp B * (ε / (2 * Real.exp B)) := mul_lt_mul_of_pos_left hh (Real.exp_pos B)
      _ = ε / 2 := by field_simp [(Real.exp_pos B).ne']
  have he0 : 0 ≤ Real.exp (B * g u) - Real.exp (C u) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (hCB u hu))
  have htotal : Real.exp (B * g u) - ∑ j ∈ Finset.range J, term j u < ε := by
    linarith [hsmall, (hJ u hu).2]
  have htotal0 : 0 ≤ Real.exp (B * g u) - ∑ j ∈ Finset.range J, term j u := by
    linarith [he0, (hJ u hu).1]
  have hcap : Real.exp (-(a * u)) * Real.exp (-B) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have := mul_nonneg ha.le hu
    linarith
  rw [heq]
  change 0 ≤ Real.exp (-(a * u)) * (Real.exp (-B) * Real.exp (B * g u)) -
    Real.exp (-(a * u)) * (Real.exp (-B) * ∑ j ∈ Finset.range J, term j u) ∧ _
  simp only [← mul_sub, ← mul_assoc, f]
  exact ⟨mul_nonneg (by positivity) htotal0, (mul_le_of_le_one_left htotal0 hcap).trans_lt htotal⟩

private theorem approximation {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, ∃ l > 0, ExpSum l (f n)) ∧
      (∀ n u, 0 ≤ u → 0 ≤ f n u ∧ f n u ≤ Real.exp (-u ^ p / 2)) ∧
      ∀ u, 0 ≤ u → Tendsto (fun n => f n u) atTop (𝓝 (Real.exp (-u ^ p))) := by
  rcases eq_or_lt_of_le hp1 with rfl | hl
  · refine ⟨fun _ u => Real.exp (-u), fun _ => ⟨1, one_pos, ?_⟩, ?_, ?_⟩
    · simpa only [one_mul] using (expSum_single (w := 1) (r := 1) (lower := 1) zero_le_one le_rfl)
    · intro _ u hu
      refine ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr ?_⟩
      rw [Real.rpow_one]
      linarith
    · intro u _
      simpa only [Real.rpow_one] using tendsto_const_nhds
  have hg (n : ℕ) : 0 < (grid n)⁻¹ := inv_pos.mpr (grid_pos n)
  choose f hf hgap using fun n => dampedKernel_approx hp hp1 n (hg n)
  refine ⟨f, fun n => ⟨_, Real.rpow_pos_of_pos (grid_pos n) _, hf n⟩, ?_, ?_⟩
  · intro n u hu
    refine ⟨?_, (sub_nonneg.mp (hgap n u hu).1).trans (dampedKernel_bound hp hp1 n hu)⟩
    obtain ⟨ι, s, w, r, hw, _, hs⟩ := hf n
    rw [hs u]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.exp_nonneg _)
  · intro u hu
    have hlim : Tendsto (fun n => dampedKernel p n u - f n u) atTop (𝓝 0) :=
      squeeze_zero (fun n => (hgap n u hu).1) (fun n => (hgap n u hu).2.le)
        (tendsto_inv_atTop_zero.comp tendsto_grid)
    simpa only [sub_sub_cancel, sub_zero] using (dampedKernel_tendsto hp hl hu).sub hlim

private theorem integrable_abs_exp {p k b : ℝ} (hp : 0 < p) (hk : -1 < k) (hb : 0 < b) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-b * |x| ^ p)) := by
  let g (x : ℝ) := |x| ^ k * Real.exp (-b * |x| ^ p)
  have hpos : IntegrableOn g (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hk hp hb).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp [g]
    rw [abs_of_pos hx]
  have hneg : IntegrableOn g (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def, g, abs_neg, neg_preimage, neg_Iic, neg_zero]
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private theorem kernel_nonneg (p s x : ℝ) : 0 ≤ kernel p s x := Real.exp_nonneg _

private theorem kernel_continuous {p s : ℝ} (hp : 0 < p) : Continuous (kernel p s) := by
  unfold kernel
  exact Real.continuous_exp.comp (((Real.continuous_rpow_const hp.le).comp
    (continuous_abs.div_const s)).neg)

private theorem density_continuous {p : ℝ} (hp : 0 < p) : Continuous (OMA.S_mo_444467.density p) := by
  rw [funext (density_eq hp)]
  exact continuous_const.mul (kernel_continuous hp)

private theorem kernel_moment_integrable {p s k : ℝ} (hp : 0 < p) (hs : 0 < s) (hk : -1 < k) :
    Integrable (fun x : ℝ => |x| ^ k * kernel p s x) := by
  convert integrable_abs_exp hp hk (inv_pos.mpr (Real.rpow_pos_of_pos hs p)) using 1
  funext x
  rw [kernel, Real.div_rpow (abs_nonneg x) hs.le]
  congr 2
  ring

private theorem density_integrable {p : ℝ} (hp : 0 < p) : Integrable (OMA.S_mo_444467.density p) := by
  rw [funext (density_eq hp)]
  apply Integrable.const_mul _
  simpa only [Real.rpow_zero, one_mul] using kernel_moment_integrable (k := 0) hp (scale_pos hp) (by norm_num)

private theorem density_second_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ => x ^ 2 * OMA.S_mo_444467.density p x) := by
  simp_rw [density_eq hp, mul_left_comm _ (height p)]
  apply Integrable.const_mul _
  simpa only [Real.rpow_two, sq_abs] using kernel_moment_integrable (k := 2) hp (scale_pos hp) (by norm_num)

private theorem ExpSum.continuous {l : ℝ} {f : ℝ → ℝ} (hf : ExpSum l f) : Continuous f := by
  obtain ⟨ι, s, w, r, _, _, h⟩ := hf
  rw [funext h]
  refine continuous_finsetSum s fun i _ => ?_
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))

private theorem approximant_integrals {p q s c k : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hc : 0 ≤ c) (hk : -1 < k) {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hbound : ∀ n u, 0 ≤ u → 0 ≤ f n u ∧ f n u ≤ Real.exp (-u ^ q / 2))
    (hlim : ∀ u, 0 ≤ u → Tendsto (fun n => f n u) atTop (𝓝 (Real.exp (-u ^ q))))
    {m : ℝ → ℝ} (hm : Continuous m) (hmle : ∀ x, |m x| ≤ |x| ^ k) :
    Tendsto (fun n => ∫ x : ℝ, m x * (c * f n ((|x| / s) ^ p))) atTop
      (𝓝 (∫ x : ℝ, m x * (c * kernel (p * q) s x))) := by
  let b := (2 * s ^ (p * q))⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos two_pos (Real.rpow_pos_of_pos hs _))
  have he (x : ℝ) : Real.exp (-((|x| / s) ^ p) ^ q / 2) = Real.exp (-b * |x| ^ (p * q)) := by
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg x) hs.le), Real.div_rpow (abs_nonneg x) hs.le]
    congr 1
    dsimp [b]
    field_simp [(Real.rpow_pos_of_pos hs (p*q)).ne']
  have hi : Integrable (fun x : ℝ => c * (|x| ^ k * Real.exp (-b * |x| ^ (p*q)))) :=
    (integrable_abs_exp (mul_pos hp hq) hk hb).const_mul c
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_) hi
    (Eventually.of_forall fun x => ?_)
  · have hcont : Continuous fun x : ℝ => (|x| / s) ^ p :=
      (Real.continuous_rpow_const hp.le).comp (continuous_abs.div_const s)
    exact (hm.mul (continuous_const.mul ((hf n).comp hcont))).aestronglyMeasurable
  · have h := hbound n ((|x| / s) ^ p) (Real.rpow_nonneg (div_nonneg (abs_nonneg x) hs.le) _)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, abs_of_nonneg h.1]
    rw [← mul_assoc, mul_comm (|m x|) c, mul_assoc]
    have h' := mul_le_mul (hmle x) h.2 h.1 (Real.rpow_nonneg (abs_nonneg x) _)
    rw [he x] at h'
    exact mul_le_mul_of_nonneg_left h' hc
  · have h := hlim ((|x| / s) ^ p) (Real.rpow_nonneg (div_nonneg (abs_nonneg x) hs.le) _)
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg x) hs.le)] at h
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul h)

private noncomputable def cosineTransform (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.cos (2 * Real.pi * x * t) * g x

private theorem cosine_factor_continuous (t : ℝ) :
    Continuous (fun x : ℝ => Real.cos (2 * Real.pi * x * t)) := by fun_prop

private theorem re_fourier_eq {g : ℝ → ℝ} (hc : Continuous g) (hi : Integrable g) (t : ℝ) :
    (𝓕 (fun x : ℝ => (g x : ℂ)) t).re = cosineTransform g t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let F (x : ℝ) := Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (g x : ℂ)
  have hF : Integrable F := by
    refine hi.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hcont : Continuous fun x : ℝ => (g x : ℂ) := Complex.continuous_ofReal.comp hc
      have hcont' : Continuous F := by unfold F; fun_prop
      exact hcont'.aestronglyMeasurable
    · dsimp only [F]
      rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  change RCLike.re (∫ x, F x) = _
  rw [← integral_re hF]
  unfold cosineTransform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (F x).re = _
  dsimp only [F]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
    show -2 * Real.pi * x * t = -(2 * Real.pi * x * t) by ring, Real.cos_neg]

private theorem cosine_gaussian {b : ℝ} (hb : 0 < b) (t : ℝ) :
    cosineTransform (fun x => Real.exp (-b * x ^ 2)) t =
      Real.sqrt (Real.pi / b) * Real.exp (-(Real.pi ^ 2 * t ^ 2 / b)) := by
  have hmass : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hcont : Continuous (fun x : ℝ => Real.exp (-b * x ^ 2)) := by fun_prop
  rw [← re_fourier_eq hcont hmass, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hF := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) ((-2 * Real.pi * t : ℝ) : ℂ)
  have hleft : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) *
      (Real.exp (-b * x ^ 2) : ℂ)) =
        ∫ x : ℝ, Complex.exp (Complex.I * ((-2 * Real.pi * t : ℝ) : ℂ) * x) *
          Complex.exp (-(b : ℂ) * x ^ 2) := by
    congr 1
    funext x
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  rw [hleft, hF]
  have hright : ((Real.sqrt (Real.pi / b) * Real.exp (-(Real.pi ^ 2 * t ^ 2 / b)) : ℝ) : ℂ) =
      (↑Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((-2 * Real.pi * t : ℝ) : ℂ) ^ 2) / (4 * (b : ℂ))) := by
    rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  rw [← hright, Complex.ofReal_re]

private theorem cosine_limit {p q s c : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hc : 0 ≤ c)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hbound : ∀ n u, 0 ≤ u → 0 ≤ f n u ∧ f n u ≤ Real.exp (-u ^ q / 2))
    (hlim : ∀ u, 0 ≤ u → Tendsto (fun n => f n u) atTop (𝓝 (Real.exp (-u ^ q)))) (t : ℝ) :
    Tendsto (fun n => cosineTransform (fun x => c * f n ((|x| / s) ^ p)) t) atTop
      (𝓝 (cosineTransform (fun x => c * kernel (p * q) s x) t)) := by
  apply approximant_integrals (k := 0) hp hq hs hc (by norm_num) hf hbound hlim
    (cosine_factor_continuous t)
  intro x
  simpa only [Real.rpow_zero] using Real.abs_cos_le_one (2 * Real.pi * x * t)

private theorem cosine_gaussian_sum {l c s : ℝ} (hl : 0 < l) (hc : 0 ≤ c) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : ExpSum l f) (t : ℝ) :
    ConvexOn ℝ (Ici 0) (fun u => cosineTransform (fun x => c * f ((|x| / s) ^ (2 : ℝ)))
      (t * Real.sqrt u)) := by
  obtain ⟨ι, S, w, r, hw, hr, h⟩ := hf
  let b (i : ι) := r i / s ^ 2
  have hb (i : ι) (hi : i ∈ S) : 0 < b i := div_pos (hl.trans_le (hr i hi)) (sq_pos_of_pos hs)
  let g (i : ι) (x : ℝ) := c * w i * Real.exp (-b i * x ^ 2)
  have heq (x : ℝ) : c * f ((|x| / s) ^ (2 : ℝ)) = ∑ i ∈ S, g i x := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, b, Real.rpow_two, div_pow, sq_abs]
    rw [show -(r i * (x ^ 2 / s ^ 2)) = -(r i / s ^ 2) * x ^ 2 by ring]
    ring
  have hft (u : ℝ) (hu : 0 ≤ u) :
      cosineTransform (fun x => c * f ((|x| / s) ^ (2 : ℝ))) (t * Real.sqrt u) =
      ∑ i ∈ S, (c * w i * Real.sqrt (Real.pi / b i)) *
        Real.exp (-(Real.pi ^ 2 * t ^ 2 / b i) * u) := by
    simp_rw [cosineTransform, heq, Finset.mul_sum]
    have hInt (i : ι) (hi : i ∈ S) : Integrable (fun x : ℝ =>
        Real.cos (2 * Real.pi * x * (t * Real.sqrt u)) * g i x) := by
      have hi' := (integrable_exp_neg_mul_sq (hb i hi)).const_mul (c * w i)
      refine hi'.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hg : Continuous (g i) := by unfold g; fun_prop
        exact ((cosine_factor_continuous _).mul hg).aestronglyMeasurable
      · simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hc (hw i hi)),
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hc (hw i hi)) (Real.exp_nonneg _))
          (Real.abs_cos_le_one _)
    rw [integral_finsetSum S hInt]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp_rw [g, mul_left_comm _ (c * w i), integral_const_mul]
    change (c * w i) * cosineTransform (fun x => Real.exp (-b i * x ^ 2)) (t * Real.sqrt u) = _
    rw [cosine_gaussian (hb i hi), mul_pow, Real.sq_sqrt hu]
    rw [show -(Real.pi ^ 2 * (t ^ 2 * u) / b i) = -(Real.pi ^ 2 * t ^ 2 / b i) * u by ring]
    ring
  refine ⟨convex_Ici 0, ?_⟩
  intro u hu v hv a d ha hd had
  have huv : 0 ≤ a * u + d * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hd hv)
  simp only [smul_eq_mul]
  rw [hft _ huv, hft _ hu, hft _ hv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  let K := -(Real.pi ^ 2 * t ^ 2 / b i)
  have hJ := convexOn_exp.2 (Set.mem_univ (K * u)) (Set.mem_univ (K * v)) ha hd had
  simp only [smul_eq_mul] at hJ
  rw [show a * (K * u) + d * (K * v) = K * (a * u + d * v) by ring] at hJ
  let C := c * w i * Real.sqrt (Real.pi / b i)
  change C * Real.exp (K * (a * u + d * v)) ≤
    a * (C * Real.exp (K * u)) + d * (C * Real.exp (K * v))
  calc
    _ ≤ C * (a * Real.exp (K * u) + d * Real.exp (K * v)) :=
      mul_le_mul_of_nonneg_left hJ
        (mul_nonneg (mul_nonneg hc (hw i hi)) (Real.sqrt_nonneg (Real.pi / b i)))
    _ = _ := by ring

private theorem cosine_convex {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (t : ℝ) :
    ConvexOn ℝ (Ici 0) (fun u => cosineTransform (OMA.S_mo_444467.density p) (t * Real.sqrt u)) := by
  have hq : 0 < p / 2 := by positivity
  obtain ⟨f, hf, hb, hl⟩ := approximation hq (by linarith)
  have hc := height_pos hp
  have hs := scale_pos hp
  have hcont (n : ℕ) : Continuous (f n) := by
    obtain ⟨l, _, h⟩ := hf n
    exact h.continuous
  let F (n : ℕ) (u : ℝ) := cosineTransform
    (fun x => height p * f n ((|x| / scale p) ^ (2 : ℝ))) (t * Real.sqrt u)
  have hlim (u : ℝ) : Tendsto (fun n => F n u) atTop
      (𝓝 (cosineTransform (OMA.S_mo_444467.density p) (t * Real.sqrt u))) := by
    rw [funext (density_eq hp)]
    have h := cosine_limit two_pos hq hs hc.le hcont hb hl (t * Real.sqrt u)
    rwa [show 2 * (p / 2) = p by ring] at h
  refine ⟨convex_Ici 0, ?_⟩
  intro u hu v hv a d ha hd had
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto' (hlim (a * u + d * v))
    ((tendsto_const_nhds.mul (hlim u)).add (tendsto_const_nhds.mul (hlim v)))
  intro n
  obtain ⟨l, hl, h⟩ := hf n
  exact (cosine_gaussian_sum hl hc.le hs h t).2 hu hv ha hd had

private theorem cosine_continuous {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g) :
    Continuous (cosineTransform g) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold ContinuousAt cosineTransform
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |g x|)
  · exact Eventually.of_forall fun u => ((cosine_factor_continuous u).mul hg).aestronglyMeasurable
  · refine Eventually.of_forall fun u => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · simpa only [Real.norm_eq_abs] using hi.norm
  · refine Eventually.of_forall fun x => ?_
    exact (by fun_prop : Continuous (fun u : ℝ => Real.cos (2 * Real.pi * x * u) * g x)).continuousAt.tendsto

private noncomputable def scaleDensity (p a x : ℝ) : ℝ :=
  OMA.S_mo_444467.density p (x / a) / a

private theorem scaleDensity_eq {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (x : ℝ) :
    scaleDensity p a x = (height p / a) * kernel p (scale p * a) x := by
  rw [scaleDensity, density_eq hp, mul_div_right_comm]
  simp only [kernel, abs_div, abs_of_pos ha, div_div, mul_comm a (scale p)]

private theorem scaleDensity_test_integrable {p a k : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hk : -1 < k) {m : ℝ → ℝ} (hm : Continuous m) (hmle : ∀ x, |m x| ≤ |x| ^ k) :
    Integrable (fun x => m x * scaleDensity p a x) := by
  have hpa : 0 < scale p * a := mul_pos (scale_pos hp) ha
  have hc : 0 ≤ height p / a := div_nonneg (height_pos hp).le ha.le
  simp_rw [scaleDensity_eq hp ha]
  refine ((kernel_moment_integrable hp hpa hk).const_mul (height p / a)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hm.mul (continuous_const.mul (kernel_continuous hp))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (kernel_nonneg _ _ _),
      ← mul_assoc, mul_comm (|m x|) (height p / a), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmle x) (kernel_nonneg _ _ _)) hc

private theorem scaleDensity_test {p a : ℝ} (ha : 0 < a) (m : ℝ → ℝ) :
    (∫ x, m x * scaleDensity p a x) = ∫ y, m (a * y) * OMA.S_mo_444467.density p y := by
  let g (y : ℝ) := m (a * y) * OMA.S_mo_444467.density p y
  have h (x : ℝ) : m x * scaleDensity p a x = a⁻¹ * g (a⁻¹ * x) := by
    simp only [scaleDensity, g, mul_inv_cancel_left₀ ha.ne', div_eq_mul_inv]
    rw [mul_comm a⁻¹ x]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left, abs_of_pos ha, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private theorem finite_scale_bound {p s c l : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hs : 0 < s)
    (hc : 0 ≤ c) (hl : 0 < l) {f : ℝ → ℝ} (hf : ExpSum l f) (t : ℝ) :
    let g (x : ℝ) := c * f ((|x| / s) ^ p)
    let m := ∫ x : ℝ, g x
    let m₂ := ∫ x : ℝ, x ^ 2 * g x
    0 < m → m * cosineTransform (OMA.S_mo_444467.density p) (t * Real.sqrt (m₂ / m)) ≤
      cosineTransform g t := by
  obtain ⟨ι, S, w, r, hw, hr, h⟩ := hf
  let g (x : ℝ) := c * f ((|x| / s) ^ p)
  let m := ∫ x : ℝ, g x
  let m₂ := ∫ x : ℝ, x ^ 2 * g x
  change 0 < m → m * cosineTransform (OMA.S_mo_444467.density p) (t * Real.sqrt (m₂ / m)) ≤
    cosineTransform g t
  intro hm
  let a (i : ι) := s / ((r i) ^ (1 / p) * scale p)
  let W (i : ι) := c * w i * a i / height p
  have hr' (i : ι) (hi : i ∈ S) : 0 < r i := hl.trans_le (hr i hi)
  have ha (i : ι) (hi : i ∈ S) : 0 < a i :=
    div_pos hs (mul_pos (Real.rpow_pos_of_pos (hr' i hi) _) (scale_pos hp))
  have hW (i : ι) (hi : i ∈ S) : 0 ≤ W i :=
    div_nonneg (mul_nonneg (mul_nonneg hc (hw i hi)) (ha i hi).le) (height_pos hp).le
  have heq (x : ℝ) : g x = ∑ i ∈ S, W i * scaleDensity p (a i) x := by
    dsimp only [g]
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [scaleDensity_eq hp (ha i hi), kernel]
    have hdiv : |x| / (scale p * a i) = |x| / s * (r i) ^ (1 / p) := by
      dsimp only [a]
      field_simp [hs.ne', (scale_pos hp).ne', (Real.rpow_pos_of_pos (hr' i hi) (1 / p)).ne']
    rw [hdiv, Real.mul_rpow (div_nonneg (abs_nonneg x) hs.le) (Real.rpow_nonneg (hr' i hi).le _),
      ← Real.rpow_mul (hr' i hi).le, one_div_mul_cancel hp.ne', Real.rpow_one,
      mul_comm ((|x| / s) ^ p) (r i)]
    dsimp only [W]
    field_simp [(ha i hi).ne', (height_pos hp).ne']
  have htest {k : ℝ} (hk : -1 < k) {u : ℝ → ℝ} (hu : Continuous u) (hub : ∀ x, |u x| ≤ |x| ^ k) :
      (∫ x, u x * g x) = ∑ i ∈ S, W i * ∫ x, u (a i * x) * OMA.S_mo_444467.density p x := by
    simp_rw [heq, Finset.mul_sum, mul_left_comm _ (W _)]
    rw [integral_finsetSum S]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_const_mul, scaleDensity_test (ha i hi)]
    · intro i hi
      exact (scaleDensity_test_integrable hp (ha i hi) hk hu hub).const_mul _
  have hM : m = ∑ i ∈ S, W i := by
    simpa [m, density_mass hp, Real.rpow_zero] using
      htest (k := 0) (u := fun _ => 1) (by norm_num) continuous_const (fun x => by simp)
  have hM₂ : m₂ = ∑ i ∈ S, W i * a i ^ 2 := by
    have H := htest (k := 2) (u := fun x => x ^ 2) (by norm_num) (continuous_id.pow 2)
      (fun x => by simp only [Real.rpow_two, sq_abs, abs_of_nonneg (sq_nonneg x), le_refl])
    simp_rw [mul_pow, mul_assoc (a _ ^ 2), integral_const_mul, density_second_moment hp, mul_one] at H
    exact H
  have hF : cosineTransform g t = ∑ i ∈ S, W i * cosineTransform (OMA.S_mo_444467.density p) (t * a i) := by
    have H := htest (k := 0) (by norm_num) (cosine_factor_continuous t)
      (fun x => by simpa only [Real.rpow_zero] using Real.abs_cos_le_one (2 * Real.pi * x * t))
    unfold cosineTransform
    rw [H]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show 2 * Real.pi * (a i * x) * t = 2 * Real.pi * x * (t * a i) by ring]
  have hw1 : ∑ i ∈ S, W i / m = 1 := by rw [← Finset.sum_div, ← hM, div_self hm.ne']
  have hwm : ∑ i ∈ S, (W i / m) • (a i ^ 2) = m₂ / m := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, ← hM₂]
  have hJ := (cosine_convex hp hp2 t).map_sum_le (t := S) (w := fun i => W i / m)
    (p := fun i => a i ^ 2) (fun i hi => div_nonneg (hW i hi) hm.le) hw1
    (fun i _ => sq_nonneg (a i))
  rw [hwm] at hJ
  simp only [smul_eq_mul] at hJ
  have hsum : (∑ i ∈ S, (W i / m) *
      cosineTransform (OMA.S_mo_444467.density p) (t * Real.sqrt (a i ^ 2))) = cosineTransform g t / m := by
    rw [hF, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.sqrt_sq (ha i hi).le, div_mul_eq_mul_div]
  rw [hsum] at hJ
  exact (le_div_iff₀ hm).1 hJ |>.trans_eq' (mul_comm _ _)

private theorem monotone_shape {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq2 : q ≤ 2) (t : ℝ) :
    cosineTransform (OMA.S_mo_444467.density q) t ≤ cosineTransform (OMA.S_mo_444467.density p) t := by
  have hq : 0 < q := hp.trans_le hpq
  have hs := scale_pos hp
  have hc := height_pos hp
  have hratio : 0 < p / q := div_pos hp hq
  obtain ⟨f, hf, hb, hpnt⟩ := approximation hratio ((div_le_one hq).2 hpq)
  have hcont (n : ℕ) : Continuous (f n) := by
    obtain ⟨_, _, h⟩ := hf n
    exact h.continuous
  let g (n : ℕ) (x : ℝ) := height p * f n ((|x| / scale p) ^ q)
  let m (n : ℕ) := ∫ x, g n x
  let m₂ (n : ℕ) := ∫ x : ℝ, x ^ 2 * g n x
  have hshape : q * (p / q) = p := by field_simp [hq.ne']
  have hmass : Tendsto m atTop (𝓝 1) := by
    have h := approximant_integrals hq hratio hs hc.le (k := 0) (by norm_num) hcont hb hpnt
      (m := fun _ => 1) continuous_const (fun x => by simp)
    simp_rw [one_mul, hshape, ← density_eq hp, density_mass hp] at h
    exact h
  have hsecond : Tendsto m₂ atTop (𝓝 1) := by
    have h := approximant_integrals hq hratio hs hc.le (k := 2) (by norm_num) hcont hb hpnt
      (m := fun x => x ^ 2) (continuous_id.pow 2) (fun x => by
        simp only [Real.rpow_two, sq_abs, abs_of_nonneg (sq_nonneg x), le_refl])
    simp_rw [hshape, ← density_eq hp, density_second_moment hp] at h
    exact h
  have hright : Tendsto (fun n => cosineTransform (g n) t) atTop
      (𝓝 (cosineTransform (OMA.S_mo_444467.density p) t)) := by
    simpa only [g, hshape, ← density_eq hp] using
      cosine_limit hq hratio hs hc.le hcont hb hpnt t
  have hquot : Tendsto (fun n => m₂ n / m n) atTop (𝓝 1) := by
    have h : Tendsto (fun n => m₂ n / m n) atTop (𝓝 ((1 : ℝ) / 1)) :=
      (hsecond.div hmass one_ne_zero).congr fun n => rfl
    simpa only [div_one] using h
  have hfreq : Tendsto (fun n => t * Real.sqrt (m₂ n / m n)) atTop (𝓝 t) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hquot).const_mul t
    simpa [Function.comp_def] using h
  have hleft : Tendsto (fun n => m n * cosineTransform (OMA.S_mo_444467.density q)
      (t * Real.sqrt (m₂ n / m n))) atTop (𝓝 (cosineTransform (OMA.S_mo_444467.density q) t)) := by
    have hcont := cosine_continuous (density_continuous hq) (density_integrable hq)
    simpa [Function.comp_def] using hmass.mul (hcont.continuousAt.tendsto.comp hfreq)
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [hmass.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
  obtain ⟨l, hl, h⟩ := hf n
  exact finite_scale_bound hq hq2 hs hc.le hl h t hn

end OMA.PowerExponential

theorem OMA.solution : type_of% @OMA.S_mo_444467.main := by
  intro p q hp hpq hq2 t
  have hq : 0 < q := hp.trans_le hpq
  simp only [OMA.S_mo_444467.transform, OMA.PowerExponential.re_fourier_eq
    (OMA.PowerExponential.density_continuous hq) (OMA.PowerExponential.density_integrable hq),
    OMA.PowerExponential.re_fourier_eq
      (OMA.PowerExponential.density_continuous hp) (OMA.PowerExponential.density_integrable hp)]
  exact OMA.PowerExponential.monotone_shape hp hpq hq2 t
