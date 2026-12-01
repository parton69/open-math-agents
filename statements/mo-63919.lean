import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_63919

open Matrix

noncomputable def gammaVolume (d : ℕ) : ℝ :=
  (Real.sqrt Real.pi)^(d*(d-1)/2) *
    (∏ i ∈ Finset.range d, Real.Gamma ((((d-i : ℕ) : ℝ)+1)/2)) /
      Real.Gamma (((d : ℝ)+3)/2)^d

-- Independent lower-triangular entries, ordered row by row.
def Entry : ℕ → Type
  | 0 => Empty
  | n+1 => Entry n ⊕ ((Fin n) ⊕ Unit)

instance entryFintype : (n : ℕ) → Fintype (Entry n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n+1 =>
      letI := entryFintype n
      inferInstanceAs (Fintype (Entry n ⊕ (Fin n ⊕ Unit)))

def column {n : ℕ} (b : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ := fun i _ => b i

def scalar (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => s

def block {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (s : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  fromBlocks A (column b) (column b)ᴴ (scalar s)

def symmetricMatrix : (n : ℕ) → (Entry n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 0
  | n+1, x =>
      (block (symmetricMatrix n (x ∘ Sum.inl)) (fun i => x (.inr (.inl i)))
        (x (.inr (.inr ())))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

abbrev Grid (ι : Type*) (N : ℕ) := ι → Set.Icc (-(N : ℤ)) (N : ℤ)

noncomputable def integerMatrixCount (d N : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Grid (Entry d) N)).filter
    (fun k => (symmetricMatrix d (fun i => ((k i).val : ℝ))).PosDef)).card

def boundedPositiveMatrices (d : ℕ) : Set (Entry d → ℝ) :=
  {x | (symmetricMatrix d x).PosDef ∧ ∀ i j, |symmetricMatrix d x i j| ≤ 1}

theorem main :
    (∀ d (A : Matrix (Fin d) (Fin d) ℝ), A.IsHermitian →
      ∃! x : Entry d → ℝ, symmetricMatrix d x = A) ∧
    (∀ d, 0 < gammaVolume d ∧
      (volume (boundedPositiveMatrices d)).toReal = gammaVolume d ∧
      Tendsto (fun N : ℕ => (integerMatrixCount d N : ℝ) / (N : ℝ)^((d+1).choose 2))
        atTop (𝓝 (gammaVolume d))) ∧
    gammaVolume 2 = 8/9 ∧ gammaVolume 3 = Real.pi^2/16 := by
  sorry

end OMA.S_mo_63919
