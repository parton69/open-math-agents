import Mathlib

/-! Grouping amplifier coefficients by residues in the two-row prime-profile argument. -/
namespace CurioSAI.ResidueMask

open Finset

/-- Summing all within-class products keeps exactly the same-class pairs. -/
theorem sum_class_products {ι κ γ R : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq γ] [CommSemiring R] (c : ι → γ) (d : κ → γ) (f : ι → R) (g : κ → R) :
    (∑ l : γ, (∑ i : ι, if c i = l then f i else 0) *
      ∑ j : κ, if d j = l then g j else 0) =
    ∑ i : ι, ∑ j : κ, if c i = d j then f i * g j else 0 := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul, mul_ite]

/-- The coefficients' common unit converts the residue condition into a lag condition. -/
theorem same_class_iff_zero_lag {D : ℕ} (a b j c : ZMod D) (hc : IsUnit c)
    (h : a-b = j*c) : a=b ↔ j=0 := by
  rw [← sub_eq_zero, h, hc.mul_left_eq_zero]

private def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
private theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
private theorem sign_not (b : Bool) : sign (!b) = -(sign b) := by cases b <;> norm_num [sign]

private def flip {γ : Type*} [DecidableEq γ] (c : γ) (σ : γ → Bool) (t : γ) : Bool :=
  if t=c then !(σ t) else σ t

private def flipEquiv {γ : Type*} [DecidableEq γ] (c : γ) : Equiv.Perm (γ → Bool) where
  toFun := flip c
  invFun := flip c
  left_inv σ := by funext t; by_cases h : t=c <;> simp [flip,h]
  right_inv σ := by funext t; by_cases h : t=c <;> simp [flip,h]

private theorem sum_sign_pair {γ : Type*} [Fintype γ] [DecidableEq γ] (c d : γ) :
    (∑ σ : γ → Bool, sign (σ c) * sign (σ d)) =
    if c=d then (Fintype.card (γ → Bool) : ℝ) else 0 := by
  by_cases h : c=d
  · subst d
    simp [sign_sq]
  · simp only [if_neg h]
    let F := fun σ : γ → Bool => sign (σ c) * sign (σ d)
    have hf (σ : γ → Bool) : F (flipEquiv c σ) = -F σ := by
      simp [F,flipEquiv,flip,Ne.symm h,sign_not]
    have hz := Equiv.sum_comp (flipEquiv c) F
    simp only [hf,sum_neg_distrib] at hz
    change (∑ σ, F σ) = 0
    linarith

/-- The bilinear test used for the signed cut norm of a finite matrix. -/
def test {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) : ℝ := ∑ i, ∑ j, u i * A i j * v j

private theorem sign_expansion {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq γ] (A : ι → κ → ℝ) (c : ι → γ) (d : κ → γ) (u : ι → ℝ) (v : κ → ℝ) :
    (∑ σ : γ → Bool, test A (fun i => sign (σ (c i))*u i) (fun j => sign (σ (d j))*v j)) =
      (Fintype.card (γ → Bool) : ℝ) * test (fun i j => if c i = d j then A i j else 0) u v := by
  unfold test
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ σ : γ → Bool, (sign (σ (c i)) * sign (σ (d j))) * (u i * A i j * v j) := by
      apply sum_congr rfl
      intro σ _
      ring
    _ = _ := by rw [← sum_mul, sum_sign_pair]; by_cases h : c i=d j <;> simp [h]

private theorem mask_bound_of_sign_tests {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [Fintype γ] [DecidableEq γ] (A : ι → κ → ℝ) (c : ι → γ) (d : κ → γ) {B : ℝ}
    (u : ι → ℝ) (v : κ → ℝ)
    (hb : ∀ σ : γ → Bool,
      |test A (fun i => sign (σ (c i)) * u i) (fun j => sign (σ (d j)) * v j)| ≤ B) :
    |test (fun i j => if c i=d j then A i j else 0) u v| ≤ B := by
  let m : ℝ := Fintype.card (γ → Bool)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  let F := fun σ : γ → Bool =>
    test A (fun i => sign (σ (c i)) * u i) (fun j => sign (σ (d j)) * v j)
  have hbound : |∑ σ, F σ| ≤ m * B := calc
    _ ≤ ∑ σ, |F σ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : γ → Bool, B := sum_le_sum fun σ _ => hb σ
    _ = _ := by simp [m, nsmul_eq_mul]
  change |∑ σ : γ → Bool, test A _ _| ≤ _ at hbound
  rw [sign_expansion, abs_mul, abs_of_pos hm] at hbound
  exact le_of_mul_le_mul_left hbound hm

/-- Restricting a matrix to equal residue classes preserves every upper bound on
its bilinear test over real vectors in the unit cubes, with constant one. -/
theorem mask_cut_bound {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq γ]
    (A : ι → κ → ℝ) (c : ι → γ) (d : κ → γ) {B : ℝ}
    (hb : ∀ u v, (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) → |test A u v| ≤ B)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    |test (fun i j => if c i=d j then A i j else 0) u v| ≤ B := by
  apply mask_bound_of_sign_tests A c d u v
  intro σ
  exact hb _ _
    (fun i => by simpa only [abs_mul, abs_sign, one_mul] using hu i)
    (fun j => by simpa only [abs_mul, abs_sign, one_mul] using hv j)

/-- The same contraction for sign vectors, the convention of the joint Dickman
paper (5.5). Each auxiliary residue sign preserves a signed vertex. -/
theorem mask_vertex_bound {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq γ]
    (A : ι → κ → ℝ) (c : ι → γ) (d : κ → γ) {B : ℝ}
    (hb : ∀ u v, (∀ i, |u i| = 1) → (∀ j, |v j| = 1) → |test A u v| ≤ B)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, |u i| = 1) (hv : ∀ j, |v j| = 1) :
    |test (fun i j => if c i=d j then A i j else 0) u v| ≤ B := by
  apply mask_bound_of_sign_tests A c d u v
  intro σ
  exact hb _ _
    (fun i => by simpa only [abs_mul, abs_sign, one_mul] using hu i)
    (fun j => by simpa only [abs_mul, abs_sign, one_mul] using hv j)

end CurioSAI.ResidueMask

#print axioms CurioSAI.ResidueMask.sum_class_products
#print axioms CurioSAI.ResidueMask.same_class_iff_zero_lag
#print axioms CurioSAI.ResidueMask.mask_cut_bound
#print axioms CurioSAI.ResidueMask.mask_vertex_bound
