import DensityOneReduction

/-!
# Uniform density one over translated exponent intervals

Finite repeated spacings give an upper Banach density zero exceptional set.
The exact counting formulation below is uniform in the starting point of
the interval. The final weird-number theorem retains the external cubic
finiteness input as an explicit parameter, with no new axiom.
-/

namespace WeirdAbundance.UniformDensityOne

open ThinShiftDensity DensityOneReduction NearCubeSuccessor
open scoped Classical

def UniformCountDensityZero (bad : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ L : ℕ, B ≤ L → ∀ x : ℕ,
    n * Nat.count (fun j => bad (x+j)) L ≤ L

def UniformCountDensityOne (good : ℕ → Prop) : Prop :=
  UniformCountDensityZero (fun k => ¬ good k)

/-- A zero-density bound uniform over every translated interval. -/
theorem finite_shift_pairs_imply_uniform_density_zero (bad : ℕ → Prop)
    (finitePairs : ∀ r : ℕ, 1 ≤ r → Set.Finite {k : ℕ | bad k ∧ bad (k+3*r)}) :
    UniformCountDensityZero bad := by
  intro n hn
  obtain ⟨T, sep⟩ := eventual_shift_separation bad finitePairs (2*n)
  have blocks (x m : ℕ) :
      Nat.count (fun j => bad (x+j)) (T+6*n*m) ≤ T+3*m := by
    induction m with
    | zero => simpa using Nat.count_le (fun j => bad (x+j)) (n:=T)
    | succ m ih =>
      have block : Nat.count (fun j => bad ((x+(T+6*n*m))+j)) (6*n) ≤ 3 := by
        simpa only [show 3*(2*n)=6*n by omega] using
          separated_block_count bad (show T ≤ x+(T+6*n*m) by omega) sep
      have block' : Nat.count (fun j => bad (x+((T+6*n*m)+j))) (6*n) ≤ 3 := by
        simpa only [Nat.add_assoc] using block
      rw [show T+6*n*(m+1)=(T+6*n*m)+6*n by ring, Nat.count_add]
      nlinarith only [ih, block']
  refine ⟨2*n*(T+3), ?_⟩
  intro L hL x
  have hn6 : 0 < 6*n := by omega
  have cover : L ≤ T+6*n*(L/(6*n)+1) := by
    have hsplit := Nat.mod_add_div L (6*n)
    have hmod := Nat.mod_lt L hn6
    nlinarith only [hsplit, hmod]
  have hc := (Nat.count_monotone (fun j => bad (x+j)) cover).trans
    (blocks x (L/(6*n)+1))
  have hcmul := Nat.mul_le_mul_left (2*n) hc
  have hdiv := Nat.div_mul_le_self L (6*n)
  nlinarith only [hcmul, hdiv, hL]

/-- Uniform density one, conditional only on the explicit finiteness input. -/
theorem unit_uniform_density_one_of_cubic_finiteness
    (finiteCubic : CubicValueFiniteness) :
    UniformCountDensityOne UnitCubicExponent :=
  finite_shift_pairs_imply_uniform_density_zero (fun k => ¬ UnitCubicExponent k)
    (finite_bad_pairs_of_cubic_finiteness finiteCubic)

#print axioms finite_shift_pairs_imply_uniform_density_zero
#print axioms unit_uniform_density_one_of_cubic_finiteness

end WeirdAbundance.UniformDensityOne
