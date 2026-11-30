import IannucciBound
#print axioms WeirdAbundance.iannucci_weird_abundance
#print axioms WeirdAbundance.iannucci_arithmetic_bound
example (k p q : ℕ) (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpodd : Odd p) (hqodd : Odd q) (hpq : p < q)
    (hw : Nat.Weird (2^k*p*q)) :
    3 * ((Finset.sum (Nat.divisors (2^k*p*q)) (fun x : ℕ => (x : ℤ)))
      - 2 * ((2^k*p*q : ℕ) : ℤ))
      < (2 : ℤ)^(k+1) * ((2 : ℤ)^(k+1)+1) :=
  WeirdAbundance.iannucci_weird_abundance k p q hk hp hq hpodd hqodd hpq hw
