import PrimeCoreAbundance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditPrimeCoreAbundance

open Finset WeirdAbundance

theorem supercritical_has_near_cube_divisor_statement_guard {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hsuper : M ^ 5 ≤ E ^ 3) :
    ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 :=
  PrimeCore.supercritical_has_near_cube_divisor hM hd hdM hp hq hE hE0 hfree hEq hsuper

theorem block_free_prime_core_statement_guard {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hprime : M.natAbs.Prime) :
    E ^ 3 < M ^ 5 :=
  PrimeCore.block_free_prime_core hM hd hdM hp hq hE hE0 hfree hEq hprime

theorem block_free_cube_minus_one_statement_guard {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (x : ℤ) (hx : 2 ≤ x) (hcore : M = x ^ 3 - 1) : E ^ 3 < M ^ 5 :=
  PrimeCore.block_free_cube_minus_one hM hd hdM hp hq hE hE0 hfree hEq x hx hcore

theorem block_free_prime_power_core_statement_guard {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (P a : ℕ) (hP : P.Prime) (hcore : M = (P : ℤ) ^ a) : E ^ 3 < M ^ 5 :=
  PrimeCore.block_free_prime_power_core hM hd hdM hp hq hE hE0 hfree hEq P a hP hcore

theorem weird_mersenne_prime_core_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) (hprime : (2 ^ (k + 1) - 1).Prime) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 < ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  PrimeCore.weird_mersenne_prime_core k p q hk hp hq hpodd hqodd hpq hw hEq hprime

theorem weird_exponent_multiple_three_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) (hthree : 3 ∣ k + 1) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 < ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  PrimeCore.weird_exponent_multiple_three k p q hk hp hq hpodd hqodd hpq hw hEq hthree

#print axioms WeirdAbundance.PrimeCore.transfer_unit_lt
#print axioms WeirdAbundance.PrimeCore.endpoint_unit_lt
#print axioms WeirdAbundance.PrimeCore.positive_supercritical_witness
#print axioms WeirdAbundance.PrimeCore.supercritical_has_near_cube_divisor
#print axioms WeirdAbundance.PrimeCore.block_free_unit_of_no_near_cube_divisor
#print axioms WeirdAbundance.PrimeCore.near_cube_lt_two_cubes
#print axioms WeirdAbundance.PrimeCore.prime_core_no_near_cube_divisor
#print axioms WeirdAbundance.PrimeCore.cube_minus_one_no_near_cube_divisor
#print axioms WeirdAbundance.PrimeCore.prime_power_core_no_near_cube_divisor
#print axioms WeirdAbundance.PrimeCore.block_free_prime_core
#print axioms WeirdAbundance.PrimeCore.block_free_cube_minus_one
#print axioms WeirdAbundance.PrimeCore.block_free_prime_power_core
#print axioms WeirdAbundance.PrimeCore.weird_mersenne_prime_core
#print axioms WeirdAbundance.PrimeCore.weird_exponent_multiple_three
#print axioms supercritical_has_near_cube_divisor_statement_guard
#print axioms block_free_prime_core_statement_guard
#print axioms block_free_cube_minus_one_statement_guard
#print axioms block_free_prime_power_core_statement_guard
#print axioms weird_mersenne_prime_core_statement_guard
#print axioms weird_exponent_multiple_three_statement_guard

end AuditPrimeCoreAbundance
