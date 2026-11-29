import DickmanCheck
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

namespace OMA.SharpAdjacent

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def logLower {R : Type*} [Field R] (z : R) : R :=
  2 * (z + z^3 / 3 + z^5 / 5)

def logUpper {R : Type*} [Field R] (z : R) : R :=
  logLower z + 2*z^7/(1-z^2)

private theorem log_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    logLower z ≤ Real.log ((1+z)/(1-z)) ∧
      Real.log ((1+z)/(1-z)) ≤ logUpper z := by
  have low := Real.sum_range_le_log_div hz hz' 3
  have high := Real.log_div_le_sum_range_add hz hz' 3
  norm_num [Finset.sum_range_succ] at low high
  constructor <;> simp only [logUpper, logLower, mul_div_assoc] <;> linarith

def reciprocal (j : ℕ) : ℚ := ((j : ℚ) + 1) / j
def bandWeight (j : ℕ) : ℚ := 1 / (2^(j-1))
def bandLogU (j : ℕ) : ℚ := logUpper (1 / (2*(j : ℚ) + 1))
def arg (j : ℕ) : ℚ := 11 * (1 - 1/(j : ℚ))
def idx (j : ℕ) : ℕ := 880*(j-1)/j
def mix (j : ℕ) : ℚ := 80*arg j - idx j
def upperEndpoint (j : ℕ) : ℚ :=
  ((1 - mix j) * (up (idx j) : ℚ) + mix j * (up (idx j + 1) : ℚ)) / scale

def tail : ℚ := 2 / (21 * 2^21)

def mediumUpper : ℚ :=
  tail + ((List.range 19).map (fun k =>
    let j := 3+k
    bandWeight j * bandLogU j)).sum

def anchorUpper : ℚ :=
  tail * upperEndpoint 22 + ((List.range 11).map (fun k =>
    let j := 11+k
    bandWeight j * ((upperEndpoint j + upperEndpoint (j+1))/2) * bandLogU j)).sum

def rhoLower : ℚ := (lo 880 : ℚ) / scale
def rhoUpper : ℚ := (up 880 : ℚ) / scale
def smoothLower : ℚ := (lo 201 : ℚ) / scale
def tagLower : ℚ := logLower (1/79 : ℚ)
def tagUpper : ℚ := logUpper (1/79 : ℚ)
def diagonal : ℚ := 2/2^11

def margin : ℚ := smoothLower - mediumUpper - diagonal
def signed : ℚ := rhoLower * margin - anchorUpper
def certifiedDensity : ℚ := (tagLower^2/2 * signed - rhoUpper * tagUpper^4/8)/3
def densityFloor : ℚ := 11662837554483019 / 10^35

theorem density_floor_checked : densityFloor < certifiedDensity := by decide +kernel
theorem density_threshold_checked : (1 : ℚ)/2^63 < densityFloor := by decide +kernel
private theorem margin_checked : 0 ≤ margin := by decide +kernel
private theorem signed_checked : 0 ≤ signed := by decide +kernel
private theorem tag_nonneg_checked : 0 ≤ tagLower := by decide +kernel

/-- The reciprocals where the floor-grid interpolation is used. -/
private theorem location (j : ℕ) (hj : 11 ≤ j) (hj' : j ≤ 22) :
    0 ≤ mix j ∧ mix j ≤ 1 ∧ 80 ≤ idx j ∧ idx j+1 ≤ 880 := by
  interval_cases j <;> norm_num [mix, arg, idx]

private theorem nodal_values {ρ : ℝ → ℝ}
    (h : NodalQuadrature (fun i => (scale : ℝ) * ρ (i/80))) {i : ℕ} (hi : i ≤ 880) :
    ((lo i : ℚ) / scale : ℚ) ≤ ρ ((i : ℝ)/80) ∧
      ρ ((i : ℝ)/80) ≤ ((up i : ℚ) / scale : ℚ) := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hn := nodal_bounds h i hi
  constructor
  · push_cast
    exact (div_le_iff₀ hs).2 (by simpa [mul_comm] using hn.1)
  · push_cast
    exact (le_div_iff₀ hs).2 (by simpa [mul_comm] using hn.2)

private theorem endpoint_bound {ρ : ℝ → ℝ}
    (h : NodalQuadrature (fun i => (scale : ℝ) * ρ (i/80)))
    (hc : ConvexOn ℝ (Set.Ici 1) ρ)
    {j : ℕ} (hj : 11 ≤ j) (hj' : j ≤ 22) :
    ρ (arg j) ≤ (upperEndpoint j : ℝ) := by
  obtain ⟨h0, h1, hx, hy⟩ := location j hj hj'
  let m : ℝ := (mix j : ℝ)
  have hm0 : 0 ≤ m := by dsimp only [m]; exact_mod_cast h0
  have hm1 : m ≤ 1 := by dsimp only [m]; exact_mod_cast h1
  have xmem : ((idx j : ℝ)/80) ∈ Set.Ici (1 : ℝ) := by
    have hxr : (80 : ℝ) ≤ idx j := by exact_mod_cast hx
    change 1 ≤ (idx j : ℝ)/80
    linarith
  have ymem : ((idx j+1 : ℕ) : ℝ)/80 ∈ Set.Ici (1 : ℝ) := by
    change 1 ≤ ((idx j+1 : ℕ) : ℝ)/80
    push_cast
    change 1 ≤ (idx j : ℝ)/80 at xmem
    linarith
  have hconv := hc.2 xmem ymem (sub_nonneg.mpr hm1) hm0 (by ring : 1 - m + m = 1)
  change
    ρ ((1-m)*((idx j : ℝ)/80) + m*(((idx j+1 : ℕ) : ℝ)/80)) ≤
      (1-m)*ρ ((idx j : ℝ)/80) + m * ρ (((idx j+1 : ℕ) : ℝ)/80) at hconv
  have eq : (1-m)*((idx j : ℝ)/80) + m*(((idx j+1 : ℕ) : ℝ)/80) = (arg j : ℝ) := by
    simp only [m, mix, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [eq] at hconv
  have hx' := (nodal_values h (i := idx j) (by omega)).2
  have hy' := (nodal_values h hy).2
  refine hconv.trans ?_
  calc
    _ ≤ (1-m)*↑((up (idx j) : ℚ)/scale) + m*↑((up (idx j+1) : ℚ)/scale) :=
      add_le_add (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hm1))
        (mul_le_mul_of_nonneg_left hy' hm0)
    _ = _ := by
      unfold upperEndpoint
      push_cast
      dsimp [m]
      ring

private theorem band_log_bound {j : ℕ} (hj : 3 ≤ j) :
    Real.log (reciprocal j) ≤ (bandLogU j : ℝ) := by
  have jp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let z : ℝ := 1 / (2*(j : ℝ)+1)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by positivity)]
    linarith
  have eq : (1+z)/(1-z) = (reciprocal j : ℝ) := by
    dsimp [z, reciprocal]
    push_cast
    field_simp
    ring
  have b := (log_bounds hz hz').2
  rw [eq] at b
  simpa [bandLogU, logUpper, logLower, z] using b

private theorem tag_bounds :
    (tagLower : ℝ) ≤ Real.log (40/39) ∧ Real.log (40/39) ≤ (tagUpper : ℝ) := by
  have b := log_bounds (z := 1/79) (by norm_num) (by norm_num)
  norm_num [tagLower, tagUpper, logLower, logUpper] at b ⊢
  exact b

/-- Continuous quadrature and reciprocal-band premises for the arithmetic.
The two moment expressions are upper bounds before any numerical rounding. -/
structure SharpAnalytic (ρ : ℝ → ℝ) (μ θ : ℝ) : Prop where
  nodal : NodalQuadrature (fun i => (scale : ℝ) * ρ (i/80))
  convex : ConvexOn ℝ (Set.Ici 1) ρ
  medium : μ ≤ (tail : ℝ) + ((List.range 19).map (fun k =>
    let j := 3+k
    (bandWeight j : ℝ) * Real.log (reciprocal j))).sum
  anchor : θ ≤ (tail : ℝ) * ρ (arg 22) + ((List.range 11).map (fun k =>
    let j := 11+k
    (bandWeight j : ℝ) * ((ρ (arg j) + ρ (arg (j+1)))/2) * Real.log (reciprocal j))).sum

private theorem medium_bound {ρ : ℝ → ℝ} {μ θ : ℝ} (h : SharpAnalytic ρ μ θ) :
    μ ≤ (mediumUpper : ℝ) := by
  refine h.medium.trans ?_
  simp only [mediumUpper, Rat.cast_add, Rat.cast_list_sum, List.map_map, Function.comp_def,
    Rat.cast_mul]
  apply add_le_add le_rfl
  apply list_sum_mono
  intro k hk
  apply mul_le_mul_of_nonneg_left (band_log_bound (by omega))
  unfold bandWeight
  push_cast
  positivity

private theorem endpoint_nonneg (j : ℕ) (hj : 11 ≤ j) (hj' : j ≤ 22) :
    (0 : ℝ) ≤ (upperEndpoint j : ℝ) := by
  have h0 : (0 : ℝ) ≤ (mix j : ℝ) := by exact_mod_cast (location j hj hj').1
  have h1 : (mix j : ℝ) ≤ 1 := by exact_mod_cast (location j hj hj').2.1
  unfold upperEndpoint
  push_cast
  exact div_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by positivity)) (mul_nonneg h0 (by positivity)))
    (by positivity)

private theorem anchor_bound {ρ : ℝ → ℝ} {μ θ : ℝ} (h : SharpAnalytic ρ μ θ) :
    θ ≤ (anchorUpper : ℝ) := by
  refine h.anchor.trans ?_
  simp only [anchorUpper, Rat.cast_add, Rat.cast_list_sum, List.map_map, Function.comp_def,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left (endpoint_bound h.nodal h.convex (by omega) (by omega))
    norm_num [tail]
  apply list_sum_mono
  intro k hk
  have hk' : k < 11 := List.mem_range.mp hk
  let j := 11+k
  have j1 : 11 ≤ j := by dsimp [j]; omega
  have j2 : j+1 ≤ 22 := by dsimp [j]; omega
  have l1 := endpoint_bound h.nodal h.convex j1 (show j ≤ 22 by omega)
  have l2 := endpoint_bound h.nodal h.convex (show 11 ≤ j+1 by omega) j2
  have log0 : 0 ≤ Real.log (reciprocal j) := by
    apply Real.log_nonneg
    have jp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    unfold reciprocal
    push_cast
    exact (one_le_div jp).2 (by linarith)
  have w0 : (0 : ℝ) ≤ (bandWeight j : ℝ) := by
    unfold bandWeight
    push_cast
    positivity
  have u0 := endpoint_nonneg j j1 (by omega)
  have u1 := endpoint_nonneg (j+1) (by omega) j2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add l1 l2)
      (by norm_num)) w0) (band_log_bound (by omega)) log0 (by positivity)

/-- The unrounded lower-bound expression from the weighted sieve. -/
noncomputable def sieveValue (ρ : ℝ → ℝ) (μ θ : ℝ) : ℝ :=
  let L := Real.log (40/39)
  (L^2/2 * (ρ 11 * (ρ (201/80) - μ - (diagonal : ℝ)) - θ) - ρ 11 * L^4/8)/3

theorem sharp_deduction {ρ : ℝ → ℝ} {μ θ : ℝ} (h : SharpAnalytic ρ μ θ) :
    (densityFloor : ℝ) < sieveValue ρ μ θ := by
  have hn := nodal_values h.nodal (i := 880) (by omega)
  have hs := (nodal_values h.nodal (i := 201) (by omega)).1
  have hlt : (rhoLower : ℝ) ≤ ρ 11 := by
    simpa only [rhoLower, Nat.cast_ofNat, show (880:ℝ)/80 = 11 by norm_num] using hn.1
  have hut : ρ 11 ≤ (rhoUpper : ℝ) := by
    simpa only [rhoUpper, Nat.cast_ofNat, show (880:ℝ)/80 = 11 by norm_num] using hn.2
  have hm := medium_bound h
  have ht := anchor_bound h
  have hmargin : (margin : ℝ) ≤ ρ (201/80) - μ - (diagonal : ℝ) := by
    have hs' : (smoothLower : ℝ) ≤ ρ (201/80) := by simpa [smoothLower] using hs
    simp only [margin, Rat.cast_sub]
    linarith
  have hmargin0 : 0 ≤ (margin : ℝ) := by exact_mod_cast margin_checked
  have hr0 : 0 ≤ (rhoLower : ℝ) := by unfold rhoLower; push_cast; positivity
  have hl0 : 0 ≤ (tagLower : ℝ) := by exact_mod_cast tag_nonneg_checked
  have hL0 := hl0.trans tag_bounds.1
  have hsigned : (signed : ℝ) ≤ ρ 11 * (ρ (201/80) - μ - (diagonal : ℝ)) - θ := by
    unfold signed
    push_cast
    exact sub_le_sub (mul_le_mul hlt hmargin hmargin0 (hr0.trans hlt)) ht
  have hsigned0 : 0 ≤ (signed : ℝ) := by exact_mod_cast signed_checked
  have p2 := pow_le_pow_left₀ hl0 tag_bounds.1 2
  have p4 := pow_le_pow_left₀ hL0 tag_bounds.2 4
  have hi : (certifiedDensity : ℝ) ≤ sieveValue ρ μ θ := by
    unfold certifiedDensity sieveValue
    push_cast
    exact div_le_div_of_nonneg_right (sub_le_sub
      (mul_le_mul (div_le_div_of_nonneg_right p2 (by norm_num)) hsigned hsigned0 (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul hut p4 (by positivity) (by linarith)) (by norm_num)))
      (by norm_num)
  have hl : (densityFloor : ℝ) < (certifiedDensity : ℝ) := by
    exact_mod_cast density_floor_checked
  exact hl.trans_le hi

end OMA.SharpAdjacent

#print axioms OMA.SharpAdjacent.density_floor_checked
#print axioms OMA.SharpAdjacent.sharp_deduction
