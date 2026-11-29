import WeightedSieve
import AdjacentDivisibilityTransfer
import DyadicLowerDensity

namespace CurioSAI.AdjacentDensity

open Finset Filter

/-- Prime-size conditions use integer powers, including the strict lower tag endpoint. -/
def smoothAt (X v n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ v ≤ X

instance (X v n : ℕ) : Decidable (smoothAt X v n) := by unfold smoothAt; infer_instance

def tags (X m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => X^13 < p^160 ∧ p^12 ≤ X

def deficient (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.centralBinom.factorization p < n.factorization p

def smallDeficient (X n : ℕ) : Finset ℕ :=
  (deficient n).filter fun p => p^3 ≤ X

theorem tag_card_le {X m : ℕ} (hX : 2^18 ≤ X) (hm : 0 < m) (hmX : m ≤ 2*X) :
    (tags X m).card ≤ 12 := by
  by_contra! h
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (show 13 ≤ (tags X m).card by omega)
  have hsub : s ⊆ m.primeFactors := fun p hp => (mem_filter.mp (hs hp)).1
  have hprod : (∏ p ∈ s, p) ≤ 2*X :=
    (Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m))).trans hmX
  have hpow : (X^13)^13 ≤ (∏ p ∈ s, p)^160 := by
    rw [← prod_pow]
    calc
      (X^13)^13 = ∏ _p ∈ s, X^13 := by simp [hcard]
      _ ≤ ∏ p ∈ s, p^160 := prod_le_prod' fun p hp => (mem_filter.mp (hs hp)).2.1.le
  have hupper := hpow.trans (Nat.pow_le_pow_left hprod 160)
  have hlarge : (2:ℕ)^160 < X^9 := lt_of_lt_of_le (by decide : (2:ℕ)^160 < (2^18)^9)
    (Nat.pow_le_pow_left hX 9)
  have hXpos : 0 < X := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hXpos 160)
  rw [mul_pow, ← pow_mul] at hupper
  rw [← pow_add] at hlt
  exact (not_lt_of_ge hupper) hlt

private theorem paid_of_empty {n : ℕ} (hn : 0 < n) (h : (deficient n).card = 0) :
    n ∣ n.centralBinom := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_contra! hbad
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have : p ∈ deficient n := mem_filter.mpr ⟨hmem, hbad⟩
  simp [card_eq_zero.mp h] at this

private theorem paid_of_small {X n : ℕ} (hn : 0 < n) (hs : smoothAt X 3 n)
    (h : (smallDeficient X n).card = 0) : n ∣ n.centralBinom := by
  apply paid_of_empty hn
  have heq : smallDeficient X n = deficient n := by
    apply filter_true_of_mem
    exact fun p hp => hs p (mem_filter.mp hp).1
  rwa [← heq]

def pairWeight (X n : ℕ) : ℕ := (tags X (n-1)).card.choose 2

def smoothTerm (X n : ℕ) : ℝ :=
  if smoothAt X 11 n ∧ smoothAt X 3 (n-1) then pairWeight X n else 0

def lowerLoss (X n : ℕ) : ℝ :=
  if smoothAt X 11 n then (pairWeight X n : ℝ) * (smallDeficient X (n-1)).card else 0

def upperLoss (X n : ℕ) : ℝ :=
  if smoothAt X 11 n then (pairWeight X n : ℝ) * (deficient n).card else 0

def excessTerm (X n : ℕ) : ℝ :=
  if smoothAt X 11 n then 3 * (((tags X (n-1)).card.choose 4 : ℕ) : ℝ) else 0

noncomputable def dyadicMean (f : ℕ → ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Ico X (2*X), f X n) / X

instance : DecidablePred (· ∈ adjacentSet) := fun n => by
  change Decidable (2 ≤ n ∧ n*(n-1) ∣ n.centralBinom)
  infer_instance

/-- The four sieve summands bound the indicator of complete adjacent divisibility pointwise. -/
theorem pointwise_sieve {X n : ℕ} (hX : 2^18 ≤ X) (hn : n ∈ Ico X (2*X)) :
    smoothTerm X n - lowerLoss X n - upperLoss X n - excessTerm X n ≤
      3 * (if n ∈ adjacentSet then (1 : ℝ) else 0) := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
  have htwo : 2 ≤ n := by omega
  by_cases hu : smoothAt X 11 n
  · let k := (tags X (n-1)).card
    let l := (smallDeficient X (n-1)).card
    let u := (deficient n).card
    have hk : k ≤ 12 := tag_card_le hX (by omega) (by omega)
    have h := CurioSAI.CompletePair.weighted_sieve k l u hk (smoothAt X 3 (n-1))
    have hreal : (if smoothAt X 3 (n-1) then ((k.choose 2 : ℕ) : ℝ) else 0) -
          (k.choose 2 : ℝ)*l - (k.choose 2 : ℝ)*u ≤
        (if smoothAt X 3 (n-1) ∧ l=0 ∧ u=0 then 3 else 0) + 3*(k.choose 4 : ℝ) := by
      exact_mod_cast h
    have hgood : smoothAt X 3 (n-1) ∧ l=0 ∧ u=0 → n ∈ adjacentSet := by
      rintro ⟨hs,hl,hr⟩
      have ha := paid_of_small (n:=n-1) (by omega) hs hl
      have hb := paid_of_empty (n:=n) (by omega) hr
      have hh := OMA.AdjacentDivisibilityTransfer.paid_powers_at_upper
        (m:=n-1) (A:=1) (B:=1) (by simpa using ha)
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hb)
      exact ⟨htwo, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mul_comm] using hh⟩
    simp only [smoothTerm,lowerLoss,upperLoss,excessTerm,hu,true_and,if_true,pairWeight]
    change (if smoothAt X 3 (n-1) then ((k.choose 2 : ℕ) : ℝ) else 0) -
      (k.choose 2 : ℝ)*l - (k.choose 2 : ℝ)*u - 3*(k.choose 4 : ℝ) ≤ _
    by_cases hall : smoothAt X 3 (n-1) ∧ l=0 ∧ u=0
    · simp only [if_pos hall] at hreal
      simp only [if_pos (hgood hall), mul_one]
      linarith
    · simp only [if_neg hall, zero_add] at hreal
      by_cases ht : n ∈ adjacentSet <;> simp only [ht, if_true, if_false, mul_one, mul_zero] <;>
        linarith only [hreal]
  · simp only [smoothTerm,lowerLoss,upperLoss,excessTerm,hu,false_and,if_false,sub_zero]
    split <;> norm_num

/-- Summing a set indicator below a natural endpoint gives its initial count. -/
theorem indicator_count (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℕ) :
    (∑ n ∈ range x, if n ∈ S then (1 : ℝ) else 0) = countBelow S x := by
  have heq : S ∩ Set.Iio x = (((range x).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [and_comm]
  rw [countBelow, heq, Set.ncard_coe_finset, ← sum_filter]
  simp

/-- The normalized sieve for the actual prime-factor counts and the actual divisor set. -/
theorem concrete_sieve :
    ∀ᶠ X : ℕ in atTop, dyadicMean smoothTerm X - dyadicMean lowerLoss X -
      dyadicMean upperLoss X - dyadicMean excessTerm X ≤
      3 * ((countBelow adjacentSet (2*X) - countBelow adjacentSet X)/X) := by
  filter_upwards [eventually_ge_atTop (2^18 : ℕ)] with X hX
  have hs := sum_le_sum fun n hn => pointwise_sieve hX (n:=n) hn
  simp only [sum_sub_distrib, ← mul_sum] at hs
  let f := fun n => if n ∈ adjacentSet then (1 : ℝ) else 0
  have hc := sum_range_add_sum_Ico f (show X ≤ 2*X by omega)
  simp only [f, indicator_count] at hc
  simp only [dyadicMean, ← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  linarith

end CurioSAI.AdjacentDensity

#print axioms CurioSAI.AdjacentDensity.tag_card_le
#print axioms CurioSAI.AdjacentDensity.concrete_sieve
