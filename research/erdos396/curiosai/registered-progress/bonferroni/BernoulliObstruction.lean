import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Sharp triple mass with pairwise independent Bernoulli coordinates

An eight-outcome probability table shows that pairwise independence with common
success probability `p` does not bound the triple success probability by `p ^ 3`.
For `1 / 2 ≤ p < 1`, the sharp bound is `p ^ 3 + (1 - p) ^ 3`. This is a finite
probabilistic example. The table models abstract Bernoulli variables.
-/

namespace BernoulliObstruction

open scoped BigOperators

abbrev Table := Bool → Bool → Bool → ℝ

def total (w : Table) : ℝ := ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, w a b c

def marginal (p : ℝ) : Bool → ℝ
  | false => 1 - p
  | true => p

def pair12 (w : Table) (a b : Bool) : ℝ := ∑ c : Bool, w a b c

def pair13 (w : Table) (a c : Bool) : ℝ := ∑ b : Bool, w a b c

def pair23 (w : Table) (b c : Bool) : ℝ := ∑ a : Bool, w a b c

/-- All four probabilities in each of the three two-coordinate marginals. -/
def PairwiseBernoulli (w : Table) (p : ℝ) : Prop :=
  ∀ a b : Bool,
    pair12 w a b = marginal p a * marginal p b ∧
    pair13 w a b = marginal p a * marginal p b ∧
    pair23 w a b = marginal p a * marginal p b

theorem single_marginals {w : Table} {p : ℝ} (h : PairwiseBernoulli w p) (a : Bool) :
    (∑ b : Bool, ∑ c : Bool, w a b c) = marginal p a ∧
    (∑ b : Bool, ∑ c : Bool, w b a c) = marginal p a ∧
    (∑ b : Bool, ∑ c : Bool, w b c a) = marginal p a := by
  constructor
  · change (∑ b : Bool, pair12 w a b) = marginal p a
    rw [Fintype.sum_bool, (h a true).1, (h a false).1]
    simp only [marginal]
    ring
  · constructor
    · change (∑ b : Bool, pair12 w b a) = marginal p a
      rw [Fintype.sum_bool, (h true a).1, (h false a).1]
      simp only [marginal]
      ring
    · change (∑ b : Bool, pair13 w b a) = marginal p a
      rw [Fintype.sum_bool, (h true a).2.1, (h false a).2.1]
      simp only [marginal]
      ring

/-- The mass at each outcome depends only on its number of `true` coordinates. -/
def extremizer (p : ℝ) : Table
  | false, false, false => 0
  | true, false, false | false, true, false | false, false, true => (1 - p) ^ 2
  | false, true, true | true, false, true | true, true, false => (1 - p) * (2 * p - 1)
  | true, true, true => p ^ 3 + (1 - p) ^ 3

theorem extremizer_nonneg {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) (a b c : Bool) :
    0 ≤ extremizer p a b c := by
  have hp₀ : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ 1 - p := by linarith
  have hr₀ : 0 ≤ 2 * p - 1 := by linarith
  cases a <;> cases b <;> cases c <;> simp only [extremizer] <;> positivity

theorem extremizer_total (p : ℝ) : total (extremizer p) = 1 := by
  simp only [total, Fintype.sum_bool, extremizer]
  ring

theorem extremizer_pairwise (p : ℝ) : PairwiseBernoulli (extremizer p) p := by
  intro a b
  cases a <;> cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pair12, pair13, pair23, Fintype.sum_bool, extremizer, marginal] <;> ring

/-- The sum of the two constant-outcome masses is fixed by the pair marginals. -/
theorem constant_outcome_sum {w : Table} {p : ℝ} (h : PairwiseBernoulli w p) :
    w true true true + w false false false = p ^ 3 + (1 - p) ^ 3 := by
  have h12 := (h true true).1
  have h23 := (h true false).2.2
  have h13 := (h false false).2.1
  simp only [pair12, pair23, pair13, Fintype.sum_bool, marginal] at h12 h23 h13
  linear_combination h12 - h23 + h13

theorem triple_mass_le {w : Table} {p : ℝ} (h : PairwiseBernoulli w p)
    (hnonneg : 0 ≤ w false false false) :
    w true true true ≤ p ^ 3 + (1 - p) ^ 3 := by
  linarith [constant_outcome_sum h]

theorem sharp_example {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p < 1) :
    ∃ w : Table, (∀ a b c, 0 ≤ w a b c) ∧ total w = 1 ∧ PairwiseBernoulli w p ∧
      w true true true = p ^ 3 + (1 - p) ^ 3 ∧ p ^ 3 < w true true true := by
  refine ⟨extremizer p, extremizer_nonneg hp hp'.le, extremizer_total p,
    extremizer_pairwise p, rfl, ?_⟩
  change p ^ 3 < p ^ 3 + (1 - p) ^ 3
  exact lt_add_of_pos_right _ (pow_pos (sub_pos.mpr hp') _)

theorem log_two_example :
    ∃ w : Table, (∀ a b c, 0 ≤ w a b c) ∧ total w = 1 ∧
      PairwiseBernoulli w (Real.log 2) ∧
      w true true true = (Real.log 2) ^ 3 + (1 - Real.log 2) ^ 3 ∧
      (Real.log 2) ^ 3 < w true true true := by
  exact sharp_example (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9])

end BernoulliObstruction

#print axioms BernoulliObstruction.single_marginals
#print axioms BernoulliObstruction.extremizer_nonneg
#print axioms BernoulliObstruction.extremizer_total
#print axioms BernoulliObstruction.extremizer_pairwise
#print axioms BernoulliObstruction.triple_mass_le
#print axioms BernoulliObstruction.sharp_example
#print axioms BernoulliObstruction.log_two_example
