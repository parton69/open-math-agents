import Mathlib.Data.Nat.Count
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Density from finitely many pairs at each fixed three-step spacing

This is a purely combinatorial theorem. Finiteness of the sets of pairs is
an explicit theorem parameter, never an axiom declaration. Density zero is
expressed in the exact natural-number formulation: for every n≥1, eventually
n times the number of exceptions below L is at most L. This is equivalent
to the usual assertion that their natural density is zero.
-/

namespace WeirdAbundance.ThinShiftDensity

open scoped Classical

def CountDensityZero (bad : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ L : ℕ, B ≤ L →
    n * Nat.count bad L ≤ L

def CountDensityOne (good : ℕ → Prop) : Prop :=
  CountDensityZero (fun k => ¬ good k)

lemma eventual_shift_separation (bad : ℕ → Prop)
    (finitePairs : ∀ r : ℕ, 1 ≤ r → Set.Finite {k : ℕ | bad k ∧ bad (k+3*r)})
    (R : ℕ) :
    ∃ T : ℕ, ∀ k : ℕ, T ≤ k → ∀ r : ℕ, 1 ≤ r → r ≤ R →
      ¬ (bad k ∧ bad (k+3*r)) := by
  induction R with
  | zero =>
    refine ⟨0, ?_⟩
    intro k hk r hr hR
    omega
  | succ R ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨B, hB⟩ := (finitePairs (R+1) (by omega)).bddAbove
    refine ⟨max T (B+1), ?_⟩
    intro k hk r hr hR hpair
    by_cases small : r ≤ R
    · exact hT k (by omega) r hr small hpair
    · have req : r=R+1 := by omega
      rw [req] at hpair
      have hle : k ≤ B := hB hpair
      omega

lemma separated_block_count (bad : ℕ → Prop) {T R x : ℕ}
    (hx : T ≤ x)
    (sep : ∀ k : ℕ, T ≤ k → ∀ r : ℕ, 1 ≤ r → r ≤ R →
      ¬ (bad k ∧ bad (k+3*r))) :
    Nat.count (fun j => bad (x+j)) (3*R) ≤ 3 := by
  let F := (Finset.range (3*R)).filter (fun j => bad (x+j))
  have noPair (a b : ℕ) (ha : a < 3*R) (hb : b < 3*R)
      (hba : bad (x+a)) (hbb : bad (x+b)) (hlt : a < b)
      (hmod : a%3=b%3) : False := by
    let r := b/3-a/3
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hR : r ≤ R := by dsimp [r]; omega
    have heq : x+b=(x+a)+3*r := by dsimp [r]; omega
    exact sep (x+a) (by omega) r hr hR ⟨hba, by rwa [← heq]⟩
  have maps : Set.MapsTo (fun j : ℕ => j%3) F (Finset.range 3) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.mod_lt j (by decide))
  have inj : (F : Set ℕ).InjOn (fun j : ℕ => j%3) := by
    intro a ha b hb eq
    obtain ⟨har, hab⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbr, hbb⟩ := Finset.mem_filter.mp hb
    have haR := Finset.mem_range.mp har
    have hbR := Finset.mem_range.mp hbr
    apply Nat.le_antisymm
    · by_contra! hn
      exact noPair b a hbR haR hbb hab hn eq.symm
    · by_contra! hn
      exact noPair a b haR hbR hab hbb hn eq
  have hc := Finset.card_le_card_of_injOn (fun j : ℕ => j%3) maps inj
  rw [Nat.count_eq_card_filter_range]
  simpa only [Finset.card_range] using hc

/-- Finite repeated spacings force a zero-density exceptional set. -/
theorem finite_shift_pairs_imply_density_zero (bad : ℕ → Prop)
    (finitePairs : ∀ r : ℕ, 1 ≤ r → Set.Finite {k : ℕ | bad k ∧ bad (k+3*r)}) :
    CountDensityZero bad := by
  intro n hn
  obtain ⟨T, sep⟩ := eventual_shift_separation bad finitePairs (2*n)
  have blocks (m : ℕ) : Nat.count bad (T+6*n*m) ≤ T+3*m := by
    induction m with
    | zero => simpa using Nat.count_le bad (n:=T)
    | succ m ih =>
      have block : Nat.count (fun j => bad ((T+6*n*m)+j)) (6*n) ≤ 3 := by
        simpa only [show 3*(2*n)=6*n by omega] using
          separated_block_count bad (show T ≤ T+6*n*m by omega) sep
      rw [show T+6*n*(m+1)=(T+6*n*m)+6*n by ring, Nat.count_add]
      nlinarith only [ih, block]
  refine ⟨2*n*(T+3), ?_⟩
  intro L hL
  have hn6 : 0 < 6*n := by omega
  have cover : L ≤ T+6*n*(L/(6*n)+1) := by
    have hsplit := Nat.mod_add_div L (6*n)
    have hmod := Nat.mod_lt L hn6
    nlinarith only [hsplit, hmod]
  have hc := (Nat.count_monotone bad cover).trans (blocks (L/(6*n)+1))
  have hcmul := Nat.mul_le_mul_left (2*n) hc
  have hdiv := Nat.div_mul_le_self L (6*n)
  nlinarith only [hcmul, hdiv, hL]

/-- The density-one implication with its finiteness input made explicit. -/
theorem finite_bad_pairs_imply_density_one (good : ℕ → Prop)
    (finitePairs : ∀ r : ℕ, 1 ≤ r →
      Set.Finite {k : ℕ | ¬ good k ∧ ¬ good (k+3*r)}) : CountDensityOne good :=
  finite_shift_pairs_imply_density_zero (fun k => ¬ good k) finitePairs

#print axioms finite_shift_pairs_imply_density_zero
#print axioms finite_bad_pairs_imply_density_one

end WeirdAbundance.ThinShiftDensity
