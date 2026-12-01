import NearCubeSuccessor
import Mathlib.Algebra.Ring.Int.Parity

/-!
# A second separation between dyadic near-cube obstructions

For odd cores, the obstruction cannot occur at both `M` and `64*M+63`.
The proof combines cube-root rounding with a short exact congruence.
This module extends, without changing, the frozen NearCubeSuccessor result.
-/

namespace WeirdAbundance.NearCubeSpacing

open NearCubeSuccessor

lemma quotient_bounds {M t s : ℤ} (ht : 2 ≤ t) (hMs : M=t*s)
    (low : t^3+t^2+t ≤ M) (high : M^2 < (t*(t+1))^3) :
    t^2+t+1 ≤ s ∧ s^2 < t*(t+1)^3 ∧ 2*s < 2*t^2+3*t+1 := by
  have ht0 : 0 < t := by omega
  have slow : t^2+t+1 ≤ s := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h ht0
    nlinarith only [hm, hMs, low]
  have shigh : s^2 < t*(t+1)^3 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    rw [hMs] at high
    nlinarith only [hm, high]
  refine ⟨slow, shigh, ?_⟩
  by_contra! h
  have hpos : 0 ≤ 2*t^2+3*t+1 := by positivity
  have hm := pow_le_pow_left₀ hpos h 2
  have hsq : 0 < (t+1)^2 := by positivity
  nlinarith only [hm, shigh, hsq]

/-- Odd near-cube cores cannot recur after two exponent-three steps. -/
theorem odd_near_cube_not_two_later {M : ℤ} (hodd : Odd M)
    (h : NearCubeCore M) : ¬ NearCubeCore (64*M+63) := by
  obtain ⟨t, ht, _, tdiv, low, high⟩ := h
  obtain ⟨s, hMs⟩ := tdiv
  have todd : Odd t := (Int.odd_mul.mp (hMs ▸ hodd)).1
  have ht0 : 0 ≤ t := by omega
  obtain ⟨slow, shigh, supper⟩ := quotient_bounds ht hMs low high
  obtain ⟨lo, hi⟩ := successor_between_even_cubes ht low high
  have lo' : (4*t)^3 < 64*M+63 := by nlinarith only [lo]
  have hi' : 64*M+63 < (4*t+2)^3 := by
    have hstep : 8*M+8 ≤ (2*t+1)^3 := by omega
    nlinarith only [hstep]
  intro hn
  obtain ⟨u, hu, _, udiv, ulow, uhigh⟩ := hn
  have utop := near_cube_below_next_cube hu uhigh
  have ulower : 4*t ≤ u := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (show 0 ≤ u+1 by omega)
      (show u+1 ≤ 4*t by omega) 3
    linarith only [hp, lo', utop]
  have uupper : u < 4*t+2 := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (show 0 ≤ 4*t+2 by omega) hn 3
    nlinarith only [hp, hi', ulow, sq_nonneg u, hu]
  obtain ⟨r, hr⟩ := udiv
  have ueq : u=4*t+1 := by
    by_contra hne
    have ue : u=4*t := by omega
    rw [ue] at hr
    have impossible : 64*M+63=4*(t*r) := by nlinarith only [hr]
    omega
  let l := 16*s-r
  have heq : 16*s-63=(4*t+1)*l := by
    dsimp [l]
    rw [ueq, hMs] at hr
    nlinarith only [hr]
  by_cases large : 7 ≤ t
  · have tlow : 4*t+1 < l := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*t+1 by omega)
      nlinarith only [hm, heq, slow, large]
    have thigh : l < 4*t+6 := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*t+1 by omega)
      nlinarith only [hm, heq, supper, ht]
    have mod4 := congrArg (fun z : ℤ => z%4) heq
    norm_num [Int.sub_emod, Int.mul_emod, Int.add_emod] at mod4
    have leq : l=4*t+5 := by omega
    rw [leq] at heq
    have hpoly : 16*s=16*t^2+24*t+68 := by nlinarith only [heq]
    have mod8 := congrArg (fun z : ℤ => z%8) hpoly
    norm_num [Int.mul_emod, Int.add_emod] at mod8
  · obtain ⟨a, ha⟩ := todd
    have cases : t=3 ∨ t=5 := by omega
    rcases cases with rfl | rfl
    · norm_num at slow shigh heq
      have sle : s ≤ 13 := by nlinarith [sq_nonneg (s-14)]
      omega
    · norm_num at slow shigh heq
      have sle : s ≤ 32 := by nlinarith [sq_nonneg (s-33)]
      omega

theorem unit_or_six_later (k : ℕ) :
    UnitCubicExponent k ∨ UnitCubicExponent (k+6) := by
  by_cases h : NearCubeCore ((2 : ℤ)^(k+1)-1)
  · right
    apply unit_of_no_near_cube
    have hodd : Odd ((2 : ℤ)^(k+1)-1) := by
      refine ⟨2^k-1, ?_⟩
      rw [pow_succ]
      ring
    have hnext := odd_near_cube_not_two_later hodd h
    have heq : (2 : ℤ)^(k+6+1)-1 = 64*((2 : ℤ)^(k+1)-1)+63 := by
      rw [show k+6+1 = (k+1)+6 by omega, pow_add]
      ring
    rwa [heq]
  · exact Or.inl (unit_of_no_near_cube k h)

lemma two_good_in_triplet (k : ℕ) :
    (UnitCubicExponent k ∧ UnitCubicExponent (k+3)) ∨
    (UnitCubicExponent k ∧ UnitCubicExponent (k+6)) ∨
    (UnitCubicExponent (k+3) ∧ UnitCubicExponent (k+6)) := by
  have h03 := unit_or_three_later k
  have h06 := unit_or_six_later k
  have h36 : UnitCubicExponent (k+3) ∨ UnitCubicExponent (k+6) := by
    simpa only [Nat.add_assoc] using unit_or_three_later (k+3)
  by_cases h0 : UnitCubicExponent k
  · rcases h36 with h3 | h6
    · exact Or.inl ⟨h0,h3⟩
    · exact Or.inr (Or.inl ⟨h0,h6⟩)
  · exact Or.inr (Or.inr ⟨h03.resolve_left h0, h06.resolve_left h0⟩)

open scoped Classical in
/-- Seven of every nine aligned exponents have the strict unit cubic bound. -/
theorem seven_of_each_nine_exponents (m : ℕ) :
    7 ≤ Nat.count (fun j => UnitCubicExponent (9*m+j)) 9 := by
  have h2 : UnitCubicExponent (9*m+2) :=
    unit_at_multiple_three_core _ ⟨3*m+1, by omega⟩
  have h5 : UnitCubicExponent (9*m+5) :=
    unit_at_multiple_three_core _ ⟨3*m+2, by omega⟩
  have h8 : UnitCubicExponent (9*m+8) :=
    unit_at_multiple_three_core _ ⟨3*m+3, by omega⟩
  have h147 : (UnitCubicExponent (9*m+1) ∧ UnitCubicExponent (9*m+4)) ∨
      (UnitCubicExponent (9*m+1) ∧ UnitCubicExponent (9*m+7)) ∨
      (UnitCubicExponent (9*m+4) ∧ UnitCubicExponent (9*m+7)) := by
    simpa only [Nat.add_assoc] using two_good_in_triplet (9*m+1)
  rcases two_good_in_triplet (9*m) with ⟨h0,h3⟩ | ⟨h0,h6⟩ | ⟨h3,h6⟩ <;>
    rcases h147 with ⟨h1,h4⟩ | ⟨h1,h7⟩ | ⟨h4,h7⟩ <;>
    simp_all [Nat.count_succ, Nat.count_zero] <;> omega

open scoped Classical in
theorem good_count_nine_blocks (m : ℕ) :
    7*m ≤ Nat.count UnitCubicExponent (9*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hblock := seven_of_each_nine_exponents m
    simp only [Nat.mul_succ, Nat.count_add]
    omega

open scoped Classical in
/-- A finite form of lower natural density at least seven ninths. -/
theorem unit_exponent_count_seven_ninths (L : ℕ) :
    7*L ≤ 9*Nat.count UnitCubicExponent L+56 := by
  have hblocks := good_count_nine_blocks (L/9)
  have hsize : 9*(L/9) ≤ L := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self L 9
  have hmono := Nat.count_monotone UnitCubicExponent hsize
  omega

/-- A later recurrence exists in the unrestricted odd-core obstruction model.
The initial core plus one is divisible by three, so this is not dyadic. -/
theorem odd_core_recurrence_at_eighteen :
    Odd (462715481 : ℤ) ∧ (3 : ℤ) ∣ 462715481+1 ∧
    NearCubeCore 462715481 ∧
    NearCubeCore ((2 : ℤ)^18*(462715481+1)-1) := by
  refine ⟨by norm_num [Int.odd_iff], by norm_num, ?_, ?_⟩
  · refine ⟨773, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨49501, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

#print axioms odd_near_cube_not_two_later
#print axioms unit_or_six_later
#print axioms seven_of_each_nine_exponents
#print axioms unit_exponent_count_seven_ninths
#print axioms odd_core_recurrence_at_eighteen

end WeirdAbundance.NearCubeSpacing
