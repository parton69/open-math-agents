import SharperStability

#print axioms WeirdAbundance.SharperStability.of_dichotomy
#print axioms WeirdAbundance.SharperStability.weird_large_abundance_localizes
#print axioms WeirdAbundance.SharperStability.tail_bound
#print axioms WeirdAbundance.SharperStability.weird_tail_bound

example (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2^k*p*q)) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 3*r^3 ≤ 2*((2 : ℤ)^(k+1)-1))
    (hlarge : ((2 : ℤ)^(k+1)-1)^2 ≤ r *
      ((Finset.sum (2^k*p*q).divisors fun x => (x : ℤ)) - 2*((2^k*p*q : ℕ) : ℤ))) :
    ((Finset.sum (2^k*p*q).divisors fun x => (x : ℤ)) - 2*((2^k*p*q : ℕ) : ℤ)) < q ∧
      (p : ℤ)-((2 : ℤ)^(k+1)-1) < r :=
  WeirdAbundance.SharperStability.weird_large_abundance_localizes
    k p q hk hp hq hpodd hqodd hpq hw r hr hscale hlarge
