/-
An actual primitive weird example within 0.001 of the quadratic coefficient two.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
The primality certificates and primitive-weird proof are reused from DyadicPrimes;
this file connects its abundance polynomial to the actual divisor sum explicitly.
-/
import DyadicPrimes

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WeirdAbundance.SquareRootExample
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Exact divisor sum of the already certified dyadic example. -/
theorem exact_sigma :
    (∑ d ∈ (748317383223732898679700898642448278997389958709248 : ℕ).divisors, d) = 1496634766447465797359401835964324389172280327402032 := by
  have h := sigma_two_prime_product (k := 50)
    DyadicPrimes.first_prime_at_seventeen DyadicPrimes.second_prime_at_seventeen
    (by norm_num) (by norm_num) (by norm_num)
  change (∑ d ∈ (748317383223732898679700898642448278997389958709248 : ℕ).divisors, d) = 1496634766447465797359401835964324389172280327402032 at h
  exact h

/-- The displayed abundance is the genuine integer-valued excess of the divisor sum. -/
theorem exact_excess :
    (∑ d ∈ (748317383223732898679700898642448278997389958709248 : ℕ).divisors, (d : ℤ)) -
      2 * (748317383223732898679700898642448278997389958709248 : ℤ) = 38679427831177500409983536 := by
  have h : (∑ d ∈ (748317383223732898679700898642448278997389958709248 : ℕ).divisors, (d : ℤ)) = (1496634766447465797359401835964324389172280327402032 : ℤ) := by
    have hc := congrArg (fun x : ℕ => (x : ℤ)) exact_sigma
    rw [Nat.cast_sum] at hc
    simpa only [Nat.cast_ofNat] using hc
  rw [h]
  norm_num

/-- This actual primitive weird number has 1.999 < E²/n < 2.
This is a certified finite example, not a proof of asymptotic actual optimality. -/
theorem near_sharp_example :
    let n : ℕ := 748317383223732898679700898642448278997389958709248
    let E : ℤ := (∑ d ∈ n.divisors, (d : ℤ)) - 2 * (n : ℤ)
    n.Weird ∧ (∀ a ∈ n.properDivisors, ¬ a.Weird) ∧ E = 38679427831177500409983536 ∧
      1999 * (n : ℤ) < 1000 * E ^ 2 ∧ E ^ 2 < 2 * (n : ℤ) := by
  dsimp only
  refine ⟨DyadicPrimes.primitive_weird_at_seventeen.1,
    DyadicPrimes.primitive_weird_at_seventeen.2, exact_excess, ?_, ?_⟩
  · simp only [Nat.cast_ofNat]
    rw [exact_excess]
    norm_num
  · simp only [Nat.cast_ofNat]
    rw [exact_excess]
    norm_num

end WeirdAbundance.SquareRootExample
