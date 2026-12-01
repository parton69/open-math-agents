import OMAStatements.S_mo_233782

open Filter MeasureTheory Set
open scoped Topology

namespace BallEnergy

abbrev Point := EuclideanSpace ℝ (Fin 3)

noncomputable def innerPotential (r s : ℝ) : ℝ := (s - 3 * r ^ 2) / (2 * r ^ 3)
noncomputable def outerPotential (s : ℝ) : ℝ := -(s ^ (-1 / 2 : ℝ))
noncomputable def radialPotential (r s : ℝ) : ℝ :=
  if s ≤ r ^ 2 then innerPotential r s else outerPotential s
noncomputable def innerSlope (r : ℝ) : ℝ := 1 / (2 * r ^ 3)
noncomputable def outerSlope (s : ℝ) : ℝ := s ^ (-3 / 2 : ℝ) / 2
noncomputable def radialSlope (r s : ℝ) : ℝ :=
  if s ≤ r ^ 2 then innerSlope r else outerSlope s

private theorem at_boundary (r : ℝ) (hr : 0 < r) :
    innerPotential r (r ^ 2) = outerPotential (r ^ 2) ∧
      innerSlope r = outerSlope (r ^ 2) := by
  have h₁ : (r ^ (2 : ℕ)) ^ (-1 / 2 : ℝ) = r⁻¹ := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num [Real.rpow_neg_one]
  have h₃ : (r ^ (2 : ℕ)) ^ (-3 / 2 : ℝ) = (r ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num [Real.rpow_neg hr.le]
  constructor
  · rw [innerPotential, outerPotential, h₁]
    field_simp [hr.ne']
    ring
  · rw [innerSlope, outerSlope, h₃]
    ring

private theorem inner_deriv (r s : ℝ) : HasDerivAt (innerPotential r) (innerSlope r) s := by
  change HasDerivAt (fun x : ℝ => (x - 3 * r ^ 2) / (2 * r ^ 3)) (1 / (2 * r ^ 3)) s
  exact ((hasDerivAt_id s).sub_const (3 * r ^ 2)).div_const (2 * r ^ 3)

private theorem outer_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt outerPotential (outerSlope s) s := by
  have h := (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hs.ne')).neg
  rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] at h
  exact h.congr_deriv (by unfold outerSlope; ring)

private theorem radial_deriv (r : ℝ) (hr : 0 < r) (s : ℝ) :
    HasDerivAt (radialPotential r) (radialSlope r s) s := by
  rcases lt_trichotomy s (r ^ 2) with hlt | heq | hgt
  · rw [radialSlope, if_pos hlt.le]
    refine (inner_deriv r s).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy
    exact if_pos hy.le
  · subst s
    obtain ⟨hvalue, hslope⟩ := at_boundary r hr
    rw [radialSlope, if_pos le_rfl]
    have left : HasDerivWithinAt (radialPotential r) (innerSlope r) (Iic (r ^ 2)) (r ^ 2) := by
      refine (inner_deriv r _).hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
      exact fun y hy => if_pos hy
    have right : HasDerivWithinAt (radialPotential r) (innerSlope r) (Ici (r ^ 2)) (r ^ 2) := by
      rw [hslope]
      refine (outer_deriv (sq_pos_of_pos hr)).hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro y hy
      change r ^ 2 ≤ y at hy
      rcases hy.eq_or_lt with h | h
      · subst y
        simpa [radialPotential] using hvalue
      · exact if_neg h.not_ge
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using left.union right)
  · rw [radialSlope, if_neg hgt.not_ge]
    refine (outer_deriv ((sq_pos_of_pos hr).trans hgt)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with y hy
    exact if_neg hy.not_ge

private theorem radial_contDiff (r : ℝ) (hr : 0 < r) : ContDiff ℝ 1 (radialPotential r) := by
  rw [contDiff_one_iff_deriv]
  have heq : deriv (radialPotential r) = radialSlope r := funext fun s => (radial_deriv r hr s).deriv
  rw [heq]
  refine ⟨fun s => (radial_deriv r hr s).differentiableAt, ?_⟩
  rw [← continuousOn_univ, ← Iic_union_Ici (a := r ^ 2)]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Iic isClosed_Ici
  · exact continuousOn_const.congr (fun _ hy => if_pos hy)
  · apply (show ContinuousOn outerSlope (Ici (r ^ 2)) from ?_).congr
    · intro s hs
      change r ^ 2 ≤ s at hs
      rcases hs.eq_or_lt with h | h
      · subst s
        simpa [radialSlope] using (at_boundary r hr).2
      · exact if_neg h.not_ge
    · intro s hs
      have hpos : 0 < s := (sq_pos_of_pos hr).trans_le hs
      exact (((continuousAt_id.rpow_const (Or.inl hpos.ne')).div_const 2).continuousWithinAt)

noncomputable def potential (r : ℝ) (x : Point) : ℝ := radialPotential r (‖x‖ ^ 2)

private theorem potential_smooth (r : ℝ) (hr : 0 < r) : ContDiff ℝ 1 (potential r) := by
  exact (radial_contDiff r hr).comp (contDiff_norm_sq ℝ)

private theorem coordinate_sq (x : Point) (i : Fin 3) (t : ℝ) :
    ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
      (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 =
      ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, x j ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji := Finset.ne_of_mem_erase hj
    simp [hji]
  rw [hsum]
  simp
  ring

private theorem coord_deriv (x : Point) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)
      (2 * (x i + t)) t := by
  simp only [coordinate_sq]
  have h := ((hasDerivAt_const t (‖x‖ ^ 2)).add
    ((hasDerivAt_id t).const_mul (2 * x i))).add ((hasDerivAt_id t).pow 2)
  exact h.congr_deriv (by simp only [id_eq]; ring)

private theorem axis_deriv (r : ℝ) (hr : 0 < r) (x : Point) (i : Fin 3) (t : ℝ) :
    deriv (fun v : ℝ => potential r (x + v • EuclideanSpace.single i (1 : ℝ))) t =
      radialSlope r (‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) * (2 * (x i + t)) :=
  ((radial_deriv r hr _).comp t (coord_deriv x i t)).deriv

private theorem inner_laplacian (r : ℝ) (hr : 0 < r) (x : Point) (hx : ‖x‖ < r) :
    OMA.S_mo_233782.hasLaplacianAt (potential r) x (3 / r ^ 3) := by
  refine ⟨fun _ => 1 / r ^ 3, ?_, ?_⟩
  · intro i
    have H : Continuous (fun t : ℝ => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) := by fun_prop
    have small : ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 < r ^ 2 := by
      simp only [zero_smul, add_zero]
      nlinarith [norm_nonneg x]
    have hgood := H.continuousAt.eventually_lt continuousAt_const small
    have hderiv : HasDerivAt (fun t : ℝ => innerSlope r * (2 * (x i + t))) (1 / r ^ 3) 0 := by
      have h := (((hasDerivAt_const (0 : ℝ) (x i)).add (hasDerivAt_id 0)).const_mul 2).const_mul
        (innerSlope r)
      exact h.congr_deriv (by unfold innerSlope; ring)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [hgood] with t ht
    rw [axis_deriv r hr, radialSlope, if_pos ht.le]
  · simp
    ring

private theorem outer_laplacian (r : ℝ) (hr : 0 < r) (x : Point) (hx : r < ‖x‖) :
    OMA.S_mo_233782.hasLaplacianAt (potential r) x 0 := by
  let s : ℝ := ‖x‖ ^ 2
  have hs : 0 < s := sq_pos_of_pos (hr.trans hx)
  refine ⟨fun i => s ^ (-3 / 2 : ℝ) - 3 * (x i) ^ 2 * s ^ (-5 / 2 : ℝ), ?_, ?_⟩
  · intro i
    let q : ℝ → ℝ := fun t => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2
    have hq : q 0 = s := by simp [q, s]
    have H : Continuous q := by unfold q; fun_prop
    have large : r ^ 2 < q 0 := by rw [hq]; dsimp [s]; nlinarith [norm_nonneg x]
    have hgood := continuousAt_const.eventually_lt H.continuousAt large
    have hderiv : HasDerivAt (fun t : ℝ => q t ^ (-3 / 2 : ℝ) * (x i + t))
        (s ^ (-3 / 2 : ℝ) - 3 * (x i) ^ 2 * s ^ (-5 / 2 : ℝ)) 0 := by
      have qd : HasDerivAt q (2 * (x i + 0)) 0 := coord_deriv x i 0
      have qpow := qd.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl (show q 0 ≠ 0 by rw [hq]; exact hs.ne'))
      have hd := qpow.mul ((hasDerivAt_const (0 : ℝ) (x i)).add (hasDerivAt_id 0))
      exact hd.congr_deriv (by
        simp only [Pi.add_apply, id_eq, add_zero, zero_add, mul_one, hq,
          show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num]
        ring)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [hgood] with t ht
    rw [axis_deriv r hr, radialSlope, if_neg ht.not_ge, outerSlope]
    change q t ^ (-3 / 2 : ℝ) / 2 * (2 * (x i + t)) = _
    ring
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    change 3 * s ^ (-3 / 2 : ℝ) - 3 * s * s ^ (-5 / 2 : ℝ) = 0
    rw [show (-3 / 2 : ℝ) = (-5 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hs.ne']
    ring

private theorem potential_decay (r : ℝ) (hr : 0 < r) :
    Tendsto (potential r) (cocompact Point) (𝓝 0) := by
  have h : Tendsto (fun x : Point => -(‖x‖⁻¹)) (cocompact Point) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := Point))).neg
  refine h.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with x hx
  have hs : r ^ 2 < ‖x‖ ^ 2 := by nlinarith
  rw [potential, radialPotential, if_neg hs.not_ge, outerPotential,
    ← Real.rpow_natCast_mul (norm_nonneg x)]
  norm_num [Real.rpow_neg_one]

end BallEnergy

open BallEnergy

/-- The uniform ball, with the normalization of the stated Laplacian. -/
theorem OMA.solution : type_of% @OMA.S_mo_233782.main := by
  intro h
  let c : ℝ := 4 * Real.pi / 3
  let k : ℝ := c ^ (1 / 3 : ℝ)
  let r : ℝ := k⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : 0 < k := Real.rpow_pos_of_pos hc _
  have hr : 0 < r := inv_pos.mpr hk
  have hk3 : k ^ 3 = c := by
    change (c ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = c
    rw [← Real.rpow_mul_natCast hc.le]
    norm_num
  have hrc : r ^ 3 * c = 1 := by
    dsimp only [r]
    rw [inv_pow, hk3, inv_mul_cancel₀ hc.ne']
  let D : Set Point := Metric.ball 0 r
  let S : Set Point := Metric.closedBall 0 r
  have hclosure : closure D = S := closure_ball _ hr.ne'
  have hv : volume S = 1 := by
    change volume (Metric.closedBall (0 : Point) r) = 1
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    rw [show Real.pi * 4 / 3 = c by dsimp [c]; ring, hrc, ENNReal.ofReal_one]
  have hnonempty : D.Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  let : ContractibleSpace D := (convex_ball (0 : Point) r).contractibleSpace hnonempty
  have hc1 := BallEnergy.potential_smooth r hr
  have hbound := h D (potential r) Metric.isOpen_ball inferInstance (hclosure.symm ▸ hv)
    hc1 (BallEnergy.potential_decay r hr) ?_ ?_
  · rw [hclosure] at hbound
    have hS : IsCompact S := isCompact_closedBall _ _
    have hp : IntegrableOn (potential r) S := hc1.continuous.continuousOn.integrableOn_compact hS
    have hconst : IntegrableOn (fun _ : Point => -k) S := integrableOn_const (by rw [hv]; simp)
    have hle : (∫ x in S, potential r x) ≤ ∫ _ : Point in S, -k := by
      refine setIntegral_mono_on hp hconst hS.measurableSet fun x hx => ?_
      have hn : ‖x‖ ≤ r := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hs : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
      rw [potential, radialPotential, if_pos hs, innerPotential]
      apply (div_le_iff₀ (by positivity : 0 < 2 * r ^ 3)).2
      have hkr : k * r = 1 := mul_inv_cancel₀ hk.ne'
      nlinarith [congrArg (fun u : ℝ => u * r ^ 2) hkr]
    rw [setIntegral_const, Measure.real, hv, ENNReal.toReal_one, one_smul] at hle
    change -(3 / 5 : ℝ) * k ≤ _ at hbound
    linarith
  · intro x hx
    rw [hclosure] at hx
    have hn : r < ‖x‖ := lt_of_not_ge (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx)
    exact BallEnergy.outer_laplacian r hr x hn
  · intro x hx
    have hn : ‖x‖ < r := by simpa [D, Metric.mem_ball, dist_zero_right] using hx
    have hval : 3 / r ^ 3 = 4 * Real.pi := by
      have hrc' : r ^ 3 * (4 * Real.pi / 3) = 1 := hrc
      apply (div_eq_iff (pow_ne_zero _ hr.ne')).2
      linarith [hrc']
    rw [← hval]
    exact BallEnergy.inner_laplacian r hr x hn
