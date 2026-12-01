import OMAStatements.S_mo_162664

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace OMA.Mo162664

open OMA.S_mo_162664

private noncomputable abbrev gaussian : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev law (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussian)

private def Wins {n : ℕ} (u : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) : Prop :=
  ∀ j, j ≠ i → x j + u j < x i + u i

private def winsSet {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | Wins u i x}

private def boundedWins {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | Wins u i x ∧ x i ∈ Icc (-c) c}

private def good {n : ℕ} (u : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i, boundedWins u c i

private theorem winsSet_measurable {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (winsSet u i) := by
  change MeasurableSet {x : Fin n → ℝ | ∀ j, j ≠ i → x j + u j < x i + u i}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  by_cases h : j = i
  · simp [h]
  · have H : MeasurableSet {x : Fin n → ℝ | x j + u j < x i + u i} :=
      measurableSet_lt
        (by fun_prop : Measurable (fun x : Fin n → ℝ => x j + u j))
        (by fun_prop : Measurable (fun x : Fin n → ℝ => x i + u i))
    simpa [h] using H

private theorem boundedWins_measurable {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    MeasurableSet (boundedWins u c i) :=
  (winsSet_measurable u i).inter (measurableSet_Icc.preimage (measurable_pi_apply i))

private theorem good_measurable {n : ℕ} (u : Fin n → ℝ) (c : ℝ) :
    MeasurableSet (good u c) :=
  MeasurableSet.iUnion (boundedWins_measurable u c)

private theorem wins_unique {n : ℕ} {u x : Fin n → ℝ} {i j : Fin n}
    (hi : Wins u i x) (hj : Wins u j x) : i = j := by
  by_contra h
  exact (not_lt_of_gt (hi j (Ne.symm h))) (hj i h)

private theorem coord_slice {n : ℕ} (i : Fin (n + 1)) (s : Set (Fin (n + 1) → ℝ))
    (hs : MeasurableSet s) :
    law (n + 1) s = ∫⁻ t, law n {y | i.insertNth t y ∈ s} ∂gaussian := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussian) i
  have hmap : (gaussian.prod (law n)).map e.symm = law (n + 1) := (hp.symm e).map_eq
  rw [← hmap, Measure.map_apply e.symm.measurable hs, Measure.prod_apply (hs.preimage e.symm.measurable)]
  rfl

private theorem ties_null {n : ℕ} (u : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    law (n + 1) {x | x i + u i = x j + u j} = 0 := by
  have hm : MeasurableSet {x : Fin (n + 1) → ℝ | x i + u i = x j + u j} :=
    measurableSet_eq_fun
      (by fun_prop : Measurable (fun x : Fin (n + 1) → ℝ => x i + u i))
      (by fun_prop : Measurable (fun x : Fin (n + 1) → ℝ => x j + u j))
  rw [coord_slice i _ hm]
  have : NullSingletonClass gaussian := nullSingletonClass_gaussianReal one_ne_zero
  have hj : ∃ k : Fin n, i.succAbove k = j := by
    simpa [Fin.range_succAbove] using (Ne.symm hij : j ≠ i)
  obtain ⟨k, rfl⟩ := hj
  have hslice (t : ℝ) : {y : Fin n → ℝ | i.insertNth (α := fun _ => ℝ) t y i + u i =
      i.insertNth (α := fun _ => ℝ) t y (i.succAbove k) + u (i.succAbove k)} =
      (fun y : Fin n → ℝ => y k) ⁻¹' {t + u i - u (i.succAbove k)} := by
    ext y
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    constructor <;> intro hy <;> linarith
  calc
    _ = ∫⁻ _ : ℝ, 0 ∂gaussian := by
      apply lintegral_congr
      intro t
      change law n {y : Fin n → ℝ | i.insertNth (α := fun _ => ℝ) t y i + u i =
        i.insertNth (α := fun _ => ℝ) t y (i.succAbove k) + u (i.succAbove k)} = 0
      rw [hslice]
      exact Measure.pi_hyperplane (fun _ : Fin n => gaussian) k _
    _ = 0 := lintegral_zero

private theorem ae_winner {n : ℕ} (u : Fin (n + 1) → ℝ) :
    ∀ᵐ x ∂law (n + 1), ∃ i, Wins u i x := by
  have htie (i j : Fin (n + 1)) : ∀ᵐ x ∂law (n + 1), i ≠ j → x i + u i ≠ x j + u j := by
    by_cases hij : i = j
    · simp [hij]
    · have hne : ∀ᵐ x ∂law (n + 1), x i + u i ≠ x j + u j := by
        simpa only [ae_iff, not_not] using ties_null u i j hij
      filter_upwards [hne] with x hx using fun _ => hx
  have ha : ∀ᵐ x ∂law (n + 1), ∀ i j, i ≠ j → x i + u i ≠ x j + u j := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr (htie i)
  filter_upwards [ha] with x hx
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j + u j)
    Finset.univ_nonempty
  exact ⟨i, fun j hj => lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hx j i hj)⟩

private def signedSwap {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k = i ∨ k = j then -x (Equiv.swap i j k) else x (Equiv.swap i j k)

private theorem signedSwap_left {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    signedSwap i j x i = -x j := by simp [signedSwap]

private theorem signedSwap_right {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    signedSwap i j x j = -x i := by simp [signedSwap]

private theorem signedSwap_other {n : ℕ} {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j)
    (x : Fin n → ℝ) : signedSwap i j x k = x k := by
  simp [signedSwap, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem signedSwap_inv {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    signedSwap i j (signedSwap i j x) = x := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [signedSwap_left, signedSwap_right, neg_neg]
  by_cases hj : k = j
  · subst k
    rw [signedSwap_right, signedSwap_left, neg_neg]
  rw [signedSwap_other hi hj, signedSwap_other hi hj]

private theorem signedSwap_preserving {n : ℕ} (i j : Fin n) :
    MeasurePreserving (signedSwap i j) (law n) (law n) := by
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (Equiv.swap i j)
  let f (k : Fin n) (v : ℝ) := if k = i ∨ k = j then -v else v
  have hp : MeasurePreserving p (law n) (law n) :=
    measurePreserving_piCongrLeft (fun _ => gaussian) (Equiv.swap i j)
  have hf (k : Fin n) : MeasurePreserving (f k) gaussian gaussian := by
    by_cases hk : k = i ∨ k = j
    · simpa [f, hk] using
        (show MeasurePreserving (fun x : ℝ => -x) gaussian gaussian from
          ⟨by fun_prop, by simpa using (gaussianReal_map_neg (μ := 0) (v := 1))⟩)
    · simpa [f, hk] using (show MeasurePreserving (fun x : ℝ => x) gaussian gaussian from MeasurePreserving.id gaussian)
  have h := (measurePreserving_pi (fun _ => gaussian) (fun _ => gaussian) hf).comp hp
  convert h using 1
  funext x k
  have hpk : p x k = x (Equiv.swap i j k) := by
    have H := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap i j)
      (β := fun _ => ℝ) x (Equiv.swap i j k)
    simpa [p] using H
  simp [signedSwap, f, Function.comp_apply, hpk]

/-- Partition the samples counted on the diagonal but lost after shifting, by their
shifted winner and the least index of a coordinate in the interval. -/
private def lost {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (i j : Fin n) : Set (Fin n → ℝ) :=
  {x | x ∈ good (fun _ => 0) c \ good u c ∧ Wins u i x ∧
    x j ∈ Icc (-c) c ∧ ∀ k, k < j → x k ∉ Icc (-c) c}

private theorem lost_measurable {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (i j : Fin n) :
    MeasurableSet (lost u c i j) := by
  refine ((good_measurable _ c).diff (good_measurable u c)).inter
    ((winsSet_measurable u i).inter ((measurableSet_Icc.preimage (measurable_pi_apply j)).inter ?_))
  change MeasurableSet {x : Fin n → ℝ | ∀ k, k < j → x k ∉ Icc (-c) c}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k < j
  · have H : MeasurableSet {x : Fin n → ℝ | x k ∉ Icc (-c) c} :=
      (measurableSet_Icc.preimage (measurable_pi_apply k)).compl
    simpa [hk] using H
  · simp [hk]

private theorem lost_disjoint {n : ℕ} (u : Fin n → ℝ) (c : ℝ) :
    Pairwise (fun a b : Fin n × Fin n => Disjoint (lost u c a.1 a.2) (lost u c b.1 b.2)) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun x ha hb => hab ?_
  change x ∈ good (fun _ => 0) c \ good u c ∧ Wins u a.1 x ∧
    x a.2 ∈ Icc (-c) c ∧ ∀ k, k < a.2 → x k ∉ Icc (-c) c at ha
  change x ∈ good (fun _ => 0) c \ good u c ∧ Wins u b.1 x ∧
    x b.2 ∈ Icc (-c) c ∧ ∀ k, k < b.2 → x k ∉ Icc (-c) c at hb
  refine Prod.ext (wins_unique ha.2.1 hb.2.1) ?_
  rcases lt_trichotomy a.2 b.2 with h | h | h
  · exact (hb.2.2.2 _ h ha.2.2.1).elim
  · exact h
  · exact (ha.2.2.2 _ h hb.2.2.1).elim

private theorem lost_image {n : ℕ} {u : Fin n → ℝ} {c : ℝ} {i j : Fin n}
    {x : Fin n → ℝ} (hx : x ∈ lost u c i j) :
    let y := signedSwap i j x
    (y ∈ good u c \ good (fun _ => 0) c) ∧ Wins u i y ∧
    c < y j ∧ ∀ k, k ≠ j → y k ≤ c := by
  obtain ⟨⟨hx0, hxu⟩, hwin, hj, _⟩ := hx
  have hbound (k : Fin n) : x k ≤ c := by
    obtain ⟨l, hl⟩ := mem_iUnion.mp hx0
    by_cases hk : k = l
    · simpa [hk] using hl.2.2
    · exact (by simpa using hl.1 k hk : x k < x l).le.trans hl.2.2
  have hlow : x i < -c := by
    by_contra! h
    exact hxu (mem_iUnion.mpr ⟨i, hwin, h, hbound i⟩)
  have hij : i ≠ j := by
    intro he
    exact (not_lt_of_ge hj.1) (he ▸ hlow)
  let y := signedSwap i j x
  have hyi : y i = -x j := signedSwap_left i j x
  have hyj : y j = -x i := signedSwap_right i j x
  have hwin' : Wins u i y := by
    intro k hk
    by_cases hkj : k = j
    · subst k
      rw [hyi, hyj]
      linarith [hwin j (Ne.symm hij)]
    · rw [hyi, show y k = x k from signedSwap_other hk hkj x]
      linarith [hwin k hk, hj.2]
  have hinterval : y i ∈ Icc (-c) c := by
    rw [hyi]
    exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
  have hhigh : c < y j := by rw [hyj]; linarith
  refine ⟨⟨mem_iUnion.mpr ⟨i, hwin', hinterval⟩, ?_⟩, hwin', hhigh, ?_⟩
  · intro hm
    obtain ⟨l, hl⟩ := mem_iUnion.mp hm
    by_cases h : j = l
    · exact (not_lt_of_ge hl.2.2) (h ▸ hhigh)
    · exact (not_lt_of_ge hl.2.2) (lt_trans hhigh (by simpa using hl.1 j h))
  · intro k hk
    by_cases hi : k = i
    · simpa [hi] using hinterval.2
    · change y k ≤ c
      rw [show y k = x k from signedSwap_other hi hk x]
      exact hbound k

private def moved {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (a : Fin n × Fin n) :
    Set (Fin n → ℝ) :=
  signedSwap a.1 a.2 ⁻¹' lost u c a.1 a.2

private theorem moved_properties {n : ℕ} {u : Fin n → ℝ} {c : ℝ}
    {a : Fin n × Fin n} {y : Fin n → ℝ} (hy : y ∈ moved u c a) :
    (y ∈ good u c \ good (fun _ => 0) c) ∧ Wins u a.1 y ∧
    c < y a.2 ∧ ∀ k, k ≠ a.2 → y k ≤ c := by
  simpa only [signedSwap_inv] using lost_image (x := signedSwap a.1 a.2 y) hy

private theorem good_mono {n : ℕ} (u : Fin (n + 1) → ℝ) (c : ℝ) :
    law (n + 1) (good (fun _ => 0) c) ≤ law (n + 1) (good u c) := by
  let zero := good (fun _ : Fin (n + 1) => 0) c
  let shifted := good u c
  let U := ⋃ a : Fin (n + 1) × Fin (n + 1), lost u c a.1 a.2
  have hU : U =ᵐ[law (n + 1)] zero \ shifted := by
    filter_upwards [ae_winner u] with x hx
    apply propext
    constructor
    · intro H
      obtain ⟨a, ha⟩ := mem_iUnion.mp H
      exact ha.1
    · intro H
      obtain ⟨i, hi⟩ := hx
      obtain ⟨z, hz⟩ := mem_iUnion.mp H.1
      let S := Finset.univ.filter (fun k : Fin (n + 1) => x k ∈ Icc (-c) c)
      have hs : S.Nonempty := ⟨z, by simpa [S] using hz.2⟩
      let j := S.min' hs
      have hj : x j ∈ Icc (-c) c := (Finset.mem_filter.mp (S.min'_mem hs)).2
      refine mem_iUnion.mpr ⟨(i, j), H, hi, hj, ?_⟩
      intro k hk Hk
      exact (not_lt_of_ge (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Hk⟩))) hk
  have hdis : Pairwise (fun a b => Disjoint (moved u c a) (moved u c b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun y ha hb => hab ?_
    have A := moved_properties ha
    have B := moved_properties hb
    refine Prod.ext (wins_unique A.2.1 B.2.1) ?_
    by_contra h
    exact (not_lt_of_ge (B.2.2.2 _ h)) A.2.2.1
  have hmono : law (n + 1) (zero \ shifted) ≤ law (n + 1) (shifted \ zero) := by
    calc
      _ = law (n + 1) U := (measure_congr hU).symm
      _ = ∑' a : Fin (n + 1) × Fin (n + 1), law (n + 1) (lost u c a.1 a.2) :=
        measure_iUnion (lost_disjoint u c) (fun a => lost_measurable u c a.1 a.2)
      _ = ∑' a : Fin (n + 1) × Fin (n + 1), law (n + 1) (moved u c a) := by
        congr 1
        funext a
        exact ((signedSwap_preserving a.1 a.2).measure_preimage
          (lost_measurable u c a.1 a.2).nullMeasurableSet).symm
      _ = law (n + 1) (⋃ a, moved u c a) := by
        symm
        exact measure_iUnion hdis (fun a => (lost_measurable u c a.1 a.2).preimage
          (signedSwap_preserving a.1 a.2).measurable)
      _ ≤ _ := measure_mono fun x hx => by
        obtain ⟨a, ha⟩ := mem_iUnion.mp hx
        exact (moved_properties ha).1
  rw [← measure_sdiff_add_inter zero (good_measurable u c),
    ← measure_sdiff_add_inter shifted (good_measurable _ c), inter_comm shifted zero]
  exact add_le_add_left hmono _

private theorem Phi_measure (t : ℝ) : ENNReal.ofReal (Phi t) = gaussian (Iic t) := by
  exact (gaussianReal_apply_eq_integral 0 one_ne_zero (Iic t)).symm

private theorem Phi_nonnegative (t : ℝ) : 0 ≤ Phi t :=
  integral_nonneg (gaussianPDFReal_nonneg 0 1)

private theorem Phi_eq_toReal (t : ℝ) : Phi t = (gaussian (Iic t)).toReal := by
  rw [← Phi_measure, ENNReal.toReal_ofReal (Phi_nonnegative t)]

private theorem Phi_pos (t : ℝ) : 0 < Phi t := by
  rw [Phi_eq_toReal]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have H := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h
  rw [Real.volume_Iic] at H
  exact ENNReal.top_ne_zero H

private theorem Phi_le_one (t : ℝ) : Phi t ≤ 1 := by
  rw [Phi_eq_toReal, ← ENNReal.toReal_one]
  apply ENNReal.toReal_mono (by simp)
  simpa only [measure_univ] using (measure_mono (μ := gaussian) (subset_univ (Iic t)))

private theorem Phi_measurable : Measurable Phi := by
  refine Monotone.measurable fun s t hst => ?_
  rw [Phi_eq_toReal, Phi_eq_toReal]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hst))

private noncomputable def factorProd {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∏ k : Fin n, Phi (t + u i - u (i.succAbove k))

private theorem factorProd_nonnegative {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) :
    0 ≤ factorProd u i t :=
  Finset.prod_nonneg fun _ _ => Phi_nonnegative _

private theorem factorProd_le_one {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) :
    factorProd u i t ≤ 1 :=
  Finset.prod_le_one (fun _ _ => Phi_nonnegative _) (fun _ _ => Phi_le_one _)

private theorem factorProd_measurable {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Measurable (factorProd u i) := by
  unfold factorProd
  exact Finset.measurable_prod _ fun k _ =>
    Phi_measurable.comp ((measurable_id.add_const _).sub_const _)

private theorem factorProd_integrable {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Integrable (factorProd u i) gaussian := by
  apply Integrable.of_bound (factorProd_measurable u i).aestronglyMeasurable 1
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (factorProd_nonnegative u i t)]
    exact factorProd_le_one u i t

private theorem pdf_factor_integrable {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Integrable (fun t => phi t * factorProd u i t) := by
  refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((measurable_gaussianPDFReal _ _).mul (factorProd_measurable u i)).aestronglyMeasurable
  · have H := factorProd_le_one u i t
    have hphi : 0 ≤ phi t := gaussianPDFReal_nonneg 0 1 t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hphi (factorProd_nonnegative u i t))]
    exact mul_le_of_le_one_right hphi H

private theorem winner_slice {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c t : ℝ) :
    law n {y | i.insertNth t y ∈ boundedWins u c i} =
      (Icc (-c) c).indicator (fun r => ENNReal.ofReal (factorProd u i r)) t := by
  by_cases ht : t ∈ Icc (-c) c
  · rw [indicator_of_mem ht]
    have hs : {y | i.insertNth t y ∈ boundedWins u c i} =
        univ.pi (fun k : Fin n => Iio (t + u i - u (i.succAbove k))) := by
      ext y
      simp only [boundedWins, mem_ofPred_eq, Fin.insertNth_apply_same, ht, and_true,
        mem_univ_pi, mem_Iio, Wins]
      constructor
      · intro H k
        have h := H (i.succAbove k) (Fin.succAbove_ne _ _)
        rw [Fin.insertNth_apply_succAbove] at h
        linarith
      · intro H j hj
        have hj' : j ∈ Set.range i.succAbove := by simpa [Fin.range_succAbove] using hj
        obtain ⟨k, rfl⟩ := hj'
        rw [Fin.insertNth_apply_succAbove]
        linarith [H k]
    rw [hs, Measure.pi_pi, factorProd, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Phi_nonnegative _)]
    have : NullSingletonClass gaussian := nullSingletonClass_gaussianReal one_ne_zero
    apply Finset.prod_congr rfl
    intro k _
    rw [Phi_measure]
    exact measure_congr Iio_ae_eq_Iic
  · rw [indicator_of_notMem ht]
    have hs : {y : Fin n → ℝ | i.insertNth t y ∈ boundedWins u c i} = ∅ := by
      ext y
      change (Wins u i (i.insertNth t y) ∧ i.insertNth (α := fun _ => ℝ) t y i ∈ Icc (-c) c) ↔ False
      rw [Fin.insertNth_apply_same]
      simp only [ht, and_false]
    rw [hs, measure_empty]

private theorem winner_volume {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ) :
    (law (n + 1) (boundedWins u c i)).toReal =
      ∫ t in Icc (-c) c, phi t * factorProd u i t := by
  rw [coord_slice i _ (boundedWins_measurable u c i)]
  simp_rw [winner_slice u i c]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (factorProd_integrable u i).restrict
      (ae_of_all _ (factorProd_nonnegative u i)),
    ENNReal.toReal_ofReal (integral_nonneg (factorProd_nonnegative u i)),
    ← integral_indicator measurableSet_Icc,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc (-c) c <;> simp [ht, smul_eq_mul, phi]

private theorem good_volume {n : ℕ} (u : Fin (n + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    h (n + 1) c u = (law (n + 1) (good u c)).toReal := by
  have hd : Pairwise (fun i j => Disjoint (boundedWins u c i) (boundedWins u c j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (wins_unique hi.1 hj.1)
  simp only [good]
  rw [measure_iUnion hd (boundedWins_measurable u c), tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp_rw [winner_volume u _ c, integral_Icc_eq_integral_Ioc]
  rw [← integral_finsetSum Finset.univ (fun i _ => (pdf_factor_integrable u i).integrableOn)]
  unfold h
  rw [intervalIntegral.integral_of_le (by linarith : -c ≤ c)]
  congr 1
  funext t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [i.prod_univ_succAbove (fun j => Phi (t + u i - u j))]
  simp only [add_sub_cancel_right]
  change phi t / Phi t * (Phi t * factorProd u i t) = phi t * factorProd u i t
  field_simp [(Phi_pos t).ne']

end OMA.Mo162664

open OMA.Mo162664 in
theorem OMA.solution : type_of% @OMA.S_mo_162664.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    intro c hc u
    rw [good_volume _ c hc.le, good_volume _ c hc.le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (good_mono u c)
