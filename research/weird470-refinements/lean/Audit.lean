import DyadicGeneral
import DyadicPrimes
import GeneralProgressions
import ImprovedAbundance
import GeneralAbundance
import Construction
import SmallOffset
import PrimeFourGap
import PrimeGapImproved
import ResidueFamily
import Stability
import ExponentProgressions


set_option autoImplicit false
set_option relaxedAutoImplicit false
open Finset
namespace AuditImproved

theorem nonfermat_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hnotfermat : p ≠ 2 ^ (k + 1) + 1) :
    5 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
      ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) + 4) := by
  exact ImprovedAbundance.weird_abundance_nonfermat k p q hk hp hq hpodd hqodd hpq hw hnotfermat

#print axioms ImprovedAbundance.block_free_five_bound
#print axioms ImprovedAbundance.weird_abundance_nonfermat
#print axioms ImprovedAbundance.weird_abundance_non_power_two_exponent
#print axioms AuditImproved.nonfermat_statement_guard

end AuditImproved

#print axioms WeirdAbundance.General.block_free_subquadratic
#print axioms WeirdAbundance.General.block_free_dichotomy
#print axioms WeirdAbundance.General.weird_abundance_dichotomy
#print axioms WeirdAbundance.General.weird_abundance_subquadratic
#print axioms WeirdAbundance.General.sharp_family_block_free
#print axioms WeirdAbundance.General.sharp_family_identity
#print axioms WeirdAbundance.General.sharp_family_scale
#print axioms WeirdAbundance.Construction.weird_of_block_free
#print axioms WeirdAbundance.Construction.residue_certificate
#print axioms WeirdAbundance.Construction.positive_parameter_family
#print axioms WeirdAbundance.Construction.weird_of_residue_parameters
#print axioms WeirdAbundance.Construction.primitive_weird_of_residue_parameters
#print axioms WeirdAbundance.Construction.parametric_example
#print axioms WeirdAbundance.Construction.subquadratic_regime_example
#print axioms WeirdAbundance.Construction.near_one_third_example
#print axioms WeirdAbundance.Construction.near_one_fifth_example

example (k p q : ℕ) (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpodd : Odd p) (hqodd : Odd q) (hpq : p < q)
    (hw : Nat.Weird (2 ^ k * p * q))
    (he : (q : ℤ) ≤ (Finset.sum (2 ^ k * p * q).divisors fun x => (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    ((Finset.sum (2 ^ k * p * q).divisors fun x => (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
        64 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  WeirdAbundance.General.weird_abundance_subquadratic k p q hk hp hq hpodd hqodd hpq hw he

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Finset
namespace AuditSmallOffset

theorem small_offset_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2^k*p*q).Weird)
    (hsmall : ((p : ℤ)-((2 : ℤ)^(k+1)-1))*((p : ℤ)-((2 : ℤ)^(k+1)-1)-2) ≤
      (2 : ℤ)^(k+1)-1) :
    let M : ℤ := (2 : ℤ)^(k+1)-1
    let E : ℤ := (∑ x ∈ (2^k*p*q).divisors, (x : ℤ))-2*((2^k*p*q : ℕ) : ℤ)
    E < q ∧ ((p : ℤ)-M+1)*E < M*((p : ℤ)+1) := by
  exact WeirdAbundance.SmallOffset.weird_small_offset k p q hk hp hq hpodd hqodd hpq hw hsmall

#print axioms WeirdAbundance.SmallOffset.block_free_small_offset
#print axioms WeirdAbundance.SmallOffset.weird_arithmetic_data
#print axioms WeirdAbundance.SmallOffset.weird_small_offset
#print axioms AuditSmallOffset.small_offset_statement_guard
end AuditSmallOffset

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Finset
namespace AuditPrimeFourGap

theorem four_gap_statement_guard (k p q : ℕ) (hk : 7 ≤ k) (hdiv4 : 4 ∣ k+1)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2^k*p*q).Weird) (hpform : p = 2^(k+1)+3) :
    5*((∑ x ∈ (2^k*p*q).divisors, (x : ℤ))-2*((2^k*p*q : ℕ) : ℤ)) ≤
      ((2 : ℤ)^(k+1)-1)^2-21*((2 : ℤ)^(k+1)-1)-110 := by
  exact WeirdAbundance.PrimeFourGap.weird_four_gap_linear k p q hk hdiv4 hp hq hpodd hqodd hpq hw hpform

#print axioms WeirdAbundance.PrimeFourGap.prime_four_gap_bound
#print axioms WeirdAbundance.PrimeFourGap.weird_four_gap_linear
#print axioms AuditPrimeFourGap.four_gap_statement_guard
end AuditPrimeFourGap


example (c : ℝ) (hc : 0 < c) (hc6 : 6 * c ^ 2 < 1)
    (h : ∀ᶠ n in Filter.atTop,
      (primeGap n : ℝ) < c * √ ((Nat.nth Nat.Prime n : ℕ) : ℝ)) :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird} :=
  WeirdResearch.gap_six_square_imp_infinite c hc hc6 h

example (k a b : ℕ) (hab : b + 3 < a)
    (hsize : a * (a + b) < 2 ^ (k + 2) + 2 * b + 2)
    (hp : (2 ^ (k + 2) - a).Prime) (hq : (2 ^ (k + 2) + b).Prime) :
    let n := 2 ^ k * (2 ^ (k + 2) - a) * (2 ^ (k + 2) + b)
    n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird :=
  WeirdResearch.melfi_endpoint k a b hab hsize hp hq

#print axioms WeirdResearch.melfi_endpoint
#print axioms WeirdResearch.endpoint_example
#print axioms WeirdResearch.gap_two_fifths_imp_infinite
#print axioms WeirdResearch.gap_parameter_imp_infinite
#print axioms WeirdResearch.gap_six_square_imp_infinite


#print axioms WeirdAbundance.ResidueFamily.parameter_family
#print axioms WeirdAbundance.ResidueFamily.primitive_weird_of_parameters
#print axioms WeirdAbundance.ResidueFamily.extended_example
#print axioms WeirdAbundance.Stability.of_dichotomy
#print axioms WeirdAbundance.Stability.weird_large_abundance_localizes
#print axioms WeirdAbundance.Stability.tail_bound
#print axioms WeirdAbundance.Stability.weird_tail_bound
#print axioms WeirdAbundance.ExponentProgressions.prime_offset_fifteen
#print axioms WeirdAbundance.ExponentProgressions.weird_abundance_fifteen

example (t p q : ℕ) (ht : 1 ≤ t) (hp : p.Prime) (hq : q.Prime)
    (hpodd : Odd p) (hqodd : Odd q) (hpq : p < q)
    (hw : Nat.Weird (2 ^ (60*t+1)*p*q)) :
    15 * ((Finset.sum (2 ^ (60*t+1)*p*q).divisors fun x => (x : ℤ)) -
      2 * ((2 ^ (60*t+1)*p*q : ℕ) : ℤ)) <
    ((2 : ℤ) ^ (60*t+2)-1)*((2 : ℤ) ^ (60*t+2)-1+15) :=
  WeirdAbundance.ExponentProgressions.weird_abundance_fifteen t p q ht hp hq hpodd hqodd hpq hw


set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditGeneralProgressions

open WeirdAbundance.GeneralProgressions Finset

theorem prime_free_statement_guard (R t j : ℕ) (hj : j ≤ R) :
    ¬ (2 ^ ((R + 4).factorial * (t + 1) + 2) + j).Prime :=
  no_prime_offset R t j hj

theorem reciprocal_statement_guard (r t p q : ℕ) (hr : 1 ≤ r)
    (ht : 64 * r ^ 3 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q)
    (hw : (2 ^ ((r + 4).factorial * (t + 1) + 1) * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ ((r + 4).factorial * (t + 1) + 2) - 1
    let E : ℤ :=
      (∑ x ∈ (2 ^ ((r + 4).factorial * (t + 1) + 1) * p * q).divisors,
        ((x : ℕ) : ℤ)) -
      2 * ((2 ^ ((r + 4).factorial * (t + 1) + 1) * p * q : ℕ) : ℤ)
    (r : ℤ) * E < M * (M + r) :=
  weird_abundance_reciprocal r t p q hr ht hp hq hpodd hqodd hpq hw

theorem pure_reciprocal_statement_guard (r t p q : ℕ) (hr : 1 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q)
    (hw : (2 ^ ((2 * r + 4).factorial *
      (t + 64 * (2 * r) ^ 3 + 1) + 1) * p * q).Weird) :
    let N : ℕ := (2 * r + 4).factorial * (t + 64 * (2 * r) ^ 3 + 1) + 2
    let M : ℤ := (2 : ℤ) ^ N - 1
    let E : ℤ :=
      (∑ x ∈ (2 ^ ((2 * r + 4).factorial *
        (t + 64 * (2 * r) ^ 3 + 1) + 1) * p * q).divisors, ((x : ℕ) : ℤ)) -
      2 * ((2 ^ ((2 * r + 4).factorial *
        (t + 64 * (2 * r) ^ 3 + 1) + 1) * p * q : ℕ) : ℤ)
    (r : ℤ) * E < M ^ 2 :=
  weird_abundance_arbitrarily_small r t p q hr hp hq hpodd hqodd hpq hw

#print axioms WeirdAbundance.GeneralProgressions.factorial_power_one
#print axioms WeirdAbundance.GeneralProgressions.no_prime_offset
#print axioms WeirdAbundance.GeneralProgressions.prime_gap
#print axioms WeirdAbundance.GeneralProgressions.weird_abundance_reciprocal
#print axioms WeirdAbundance.GeneralProgressions.weird_abundance_arbitrarily_small
#print axioms prime_free_statement_guard
#print axioms reciprocal_statement_guard
#print axioms pure_reciprocal_statement_guard

end AuditGeneralProgressions


#print axioms WeirdAbundance.DyadicFamily.admissible
#print axioms WeirdAbundance.DyadicFamily.primitive_weird_of_primes
#print axioms WeirdAbundance.DyadicFamily.fifth_degree_bounds
#print axioms WeirdAbundance.DyadicFamily.cubic_lower_bound
#print axioms WeirdAbundance.DyadicPrimes.first_prime_at_seventeen
#print axioms WeirdAbundance.DyadicPrimes.second_prime_at_seventeen
#print axioms WeirdAbundance.DyadicPrimes.primitive_weird_at_seventeen
#print axioms WeirdAbundance.DyadicPrimes.excess_at_seventeen


#print axioms WeirdAbundance.DyadicGeneral.core_identity
#print axioms WeirdAbundance.DyadicGeneral.residue_identity
#print axioms WeirdAbundance.DyadicGeneral.admissible
#print axioms WeirdAbundance.DyadicGeneral.primitive_weird_of_primes

#print axioms WeirdAbundance.iannucci_weird_abundance
