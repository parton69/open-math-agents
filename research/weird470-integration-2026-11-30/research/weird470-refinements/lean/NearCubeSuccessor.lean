import PrimeCoreAbundance
import Mathlib.Data.Nat.Count

/-!
# Separation of supercritical dyadic cores

The near-cube divisor obstruction for `E^3 ≥ M^5` cannot hold simultaneously
at `M` and `8*M+7`. The second core has even integer cube-root floor whenever
the first core lies in the obstruction interval, whereas its required
cube-root divisor would divide the odd number `8*M+7`.

For dyadic cores this separates exponents by three. Every cubic abundance
statement continues to require `E ≥ q`.
-/

namespace WeirdAbundance.NearCubeSuccessor

open PrimeCore

def NearCubeCore (M : ℤ) : Prop :=
  ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
    t^3+t^2+t ≤ M ∧ M^2 < (t*(t+1))^3

lemma near_cube_below_next_cube {M t : ℤ} (ht : 2 ≤ t)
    (high : M^2 < (t*(t+1))^3) : M < (t+1)^3 := by
  have ht0 : 0 ≤ t := by omega
  have hs : t*(t+1) < (t+1)^2 := by nlinarith
  have hc := pow_lt_pow_left₀ hs (show 0 ≤ t*(t+1) by positivity)
    (by decide : (3 : ℕ) ≠ 0)
  have hc' : (t*(t+1))^3 < ((t+1)^3)^2 := by nlinarith only [hc]
  by_contra! h
  have hp := pow_le_pow_left₀ (show 0 ≤ (t+1)^3 by positivity) h 2
  nlinarith only [hp, high, hc']

/-- The scale following a near-cube core has an even integer cube-root floor. -/
lemma successor_between_even_cubes {M t : ℤ} (ht : 2 ≤ t)
    (low : t^3+t^2+t ≤ M) (high : M^2 < (t*(t+1))^3) :
    (2*t)^3 < 8*M+7 ∧ 8*M+7 < (2*t+1)^3 := by
  have ht0 : 0 ≤ t := by omega
  constructor
  · nlinarith only [low, sq_nonneg t, ht]
  · let A : ℤ := 8*t^3+12*t^2+6*t-6
    have hA0 : 0 ≤ A := by
      dsimp [A]
      have ht3 : 0 ≤ t^3 := by positivity
      nlinarith only [ht3, sq_nonneg t, ht]
    have hu : 0 ≤ t-2 := by omega
    have hpositive : 0 < 48*(t-2)^4+368*(t-2)^3+
        948*(t-2)^2+840*(t-2)+100 := by positivity
    have identity : A^2-64*(t*(t+1))^3 =
        48*(t-2)^4+368*(t-2)^3+948*(t-2)^2+840*(t-2)+100 := by
      dsimp [A]
      ring
    have hstrict : 64*(t*(t+1))^3 < A^2 := by
      nlinarith only [identity, hpositive]
    by_contra! h
    have hAM : A ≤ 8*M := by dsimp [A]; nlinarith only [h]
    have hpow := pow_le_pow_left₀ hA0 hAM 2
    nlinarith only [hpow, high, hstrict]

/-- No two cores related by `M' = 8M+7` have the supercritical obstruction. -/
theorem near_cube_not_successor {M : ℤ} (h : NearCubeCore M) :
    ¬ NearCubeCore (8*M+7) := by
  obtain ⟨t, ht, _, _, low, high⟩ := h
  obtain ⟨lo, hi⟩ := successor_between_even_cubes ht low high
  intro hn
  obtain ⟨u, hu, _, udiv, ulow, uhigh⟩ := hn
  have ht0 : 0 ≤ t := by omega
  have hu0 : 0 ≤ u := by omega
  have utop := near_cube_below_next_cube hu uhigh
  have ulower : 2*t ≤ u := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (show 0 ≤ u+1 by omega)
      (show u+1 ≤ 2*t by omega) 3
    linarith only [hp, lo, utop]
  have uupper : u ≤ 2*t := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (show 0 ≤ 2*t+1 by omega)
      (show 2*t+1 ≤ u by omega) 3
    have uq : 0 ≤ u^2 := sq_nonneg u
    linarith only [hp, hi, ulow, uq, hu]
  have ueq : u = 2*t := by omega
  obtain ⟨r, hr⟩ := udiv
  rw [ueq] at hr
  have impossible : 8*M+7 = 2*(t*r) := by nlinarith only [hr]
  omega

def tupleExcess (k p q : ℕ) : ℤ :=
  (∑ x ∈ (2^k*p*q).divisors, (x : ℤ)) - 2*((2^k*p*q : ℕ) : ℤ)

/-- Every eligible high-excess weird prime tuple at this exponent has unit
cubic coefficient. The implication is vacuous for the unused exponent zero. -/
def UnitCubicExponent (k : ℕ) : Prop :=
  ∀ p q : ℕ, 1 ≤ k → p.Prime → q.Prime → Odd p → Odd q → p < q →
    (2^k*p*q).Weird → (q : ℤ) ≤ tupleExcess k p q →
    (tupleExcess k p q)^3 < ((2 : ℤ)^(k+1)-1)^5

lemma unit_of_no_near_cube (k : ℕ)
    (hno : ¬ NearCubeCore ((2 : ℤ)^(k+1)-1)) : UnitCubicExponent k := by
  intro p q hk hp hq hpodd hqodd hpq hw hEq
  let M : ℤ := (2 : ℤ)^(k+1)-1
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ)-M ∧ Even ((p : ℤ)-M) ∧
    (p : ℤ)-M < M ∧ tupleExcess k p q = M*((p : ℤ)+1)-((p : ℤ)-M)*q ∧
    0 < tupleExcess k p q ∧ BlockFree M p q (tupleExcess k p q) at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hpq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  exact block_free_unit_of_no_near_cube_divisor hM hd hdM
    (by ring : (p : ℤ) = M+((p : ℤ)-M)) hpq' hE hE0 hfree hEq hno

/-- Counterexamples to the unit cubic bound cannot occur three exponents apart. -/
theorem unit_or_three_later (k : ℕ) :
    UnitCubicExponent k ∨ UnitCubicExponent (k+3) := by
  by_cases h : NearCubeCore ((2 : ℤ)^(k+1)-1)
  · right
    apply unit_of_no_near_cube
    have hnext := near_cube_not_successor h
    have heq : (2 : ℤ)^(k+3+1)-1 = 8*((2 : ℤ)^(k+1)-1)+7 := by
      rw [show k+3+1 = (k+1)+3 by omega, pow_add]
      ring
    rwa [heq]
  · exact Or.inl (unit_of_no_near_cube k h)

lemma unit_at_multiple_three_core (k : ℕ) (hthree : 3 ∣ k+1) :
    UnitCubicExponent k := by
  intro p q hk hp hq hpodd hqodd hpq hw hEq
  exact weird_exponent_multiple_three k p q hk hp hq hpodd hqodd hpq hw hEq hthree

open scoped Classical in
/-- At least four of every six aligned exponents have the strict unit cubic
bound for all eligible actual weird prime tuples. -/
theorem four_of_each_six_exponents (m : ℕ) :
    4 ≤ ((Finset.range 6).filter (fun j => UnitCubicExponent (6*m+j))).card := by
  classical
  have h2 : UnitCubicExponent (6*m+2) :=
    unit_at_multiple_three_core _ ⟨2*m+1, by omega⟩
  have h5 : UnitCubicExponent (6*m+5) :=
    unit_at_multiple_three_core _ ⟨2*m+2, by omega⟩
  obtain ⟨a, ha, hagood⟩ : ∃ a : ℕ, (a=0 ∨ a=3) ∧ UnitCubicExponent (6*m+a) := by
    rcases unit_or_three_later (6*m) with h0 | h3
    · exact ⟨0, Or.inl rfl, by simpa using h0⟩
    · exact ⟨3, Or.inr rfl, h3⟩
  obtain ⟨b, hb, hbgood⟩ : ∃ b : ℕ, (b=1 ∨ b=4) ∧ UnitCubicExponent (6*m+b) := by
    rcases unit_or_three_later (6*m+1) with h1 | h4
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨4, Or.inr rfl, by simpa only [Nat.add_assoc] using h4⟩
  have hcard : ({a,b,2,5} : Finset ℕ).card = 4 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hsub : ({a,b,2,5} : Finset ℕ) ⊆
      (Finset.range 6).filter (fun j => UnitCubicExponent (6*m+j)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      omega
    · rcases hj with rfl | rfl | rfl | rfl
      · exact hagood
      · exact hbgood
      · exact h2
      · exact h5
  have hle := Finset.card_le_card hsub
  rwa [hcard] at hle

open scoped Classical in
/-- The first `6m` exponents contain at least `4m` good exponents. -/
theorem good_count_blocks (m : ℕ) :
    4*m ≤ Nat.count UnitCubicExponent (6*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hblock : 4 ≤ Nat.count (fun j => UnitCubicExponent (6*m+j)) 6 := by
      rw [Nat.count_eq_card_filter_range]
      exact four_of_each_six_exponents m
    simp only [Nat.mul_succ, Nat.count_add]
    omega

open scoped Classical in
/-- A finite form of lower natural density at least two thirds. This counts
exponents, not weird numbers or prime tuples. -/
theorem unit_exponent_count_lower_bound (L : ℕ) :
    2*L ≤ 3*Nat.count UnitCubicExponent L+10 := by
  have hblocks := good_count_blocks (L/6)
  have hsize : 6*(L/6) ≤ L := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self L 6
  have hmono := Nat.count_monotone UnitCubicExponent hsize
  omega

#print axioms near_cube_not_successor
#print axioms unit_or_three_later
#print axioms four_of_each_six_exponents
#print axioms unit_exponent_count_lower_bound

end WeirdAbundance.NearCubeSuccessor
