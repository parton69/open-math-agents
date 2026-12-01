import BelowCubePrimes

example (m p q : ℕ) (c : ℤ) (hm : 4 ≤ m) (hc : 2 ≤ c)
    (hx : c^3+c-1 ≤ (2 : ℤ)^m) (hp : p.Prime) (hq : q.Prime)
    (hpd : (p : ℤ) = WeirdAbundance.BelowCube.first ((2 : ℤ)^m) c)
    (hqd : (q : ℤ) = WeirdAbundance.BelowCube.second ((2 : ℤ)^m) c) :
    (2^(3*m-1)*p*q).Weird ∧
      ∀ a ∈ (2^(3*m-1)*p*q).properDivisors, ¬ a.Weird :=
  WeirdAbundance.BelowCube.primitive_weird_of_primes m p q c hm hc hx hp hq hpd hqd

#print axioms WeirdAbundance.BelowCube.admissible
#print axioms WeirdAbundance.BelowCube.primitive_weird_of_primes
#print axioms WeirdAbundance.BelowCube.bezout_identity
#print axioms WeirdAbundance.BelowCubePrimes.prime_35185446092353
#print axioms WeirdAbundance.BelowCubePrimes.prime_1152675213985517041
#print axioms WeirdAbundance.BelowCubePrimes.primitive_weird_at_fifteen
