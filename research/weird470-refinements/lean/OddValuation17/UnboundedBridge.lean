/-
Unbounded classification by the three-free cofactor and its sharp lower bound.
The finite classifier is an explicit hypothesis in this bridge. Its actual
kernel-checked implementation is supplied by OddValuation17Unbounded.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
-/
import OddValuation17.Bridge
import OddBoundary19

namespace OddValuation17.Unbounded
open OddHighExponent Finset

private theorem abundant_dvd_primitive_eq {n N : ℕ} (hn : n.Abundant)
    (hN : N.Abundant) (primitive : ∀ d ∈ N.properDivisors, d.Deficient)
    (hdiv : n ∣ N) : n=N := by
  have hle := Nat.le_of_dvd hN.pos hdiv
  by_contra hne
  have hlt : n<N := by omega
  exact (not_lt_of_gt hn) (primitive n (Nat.mem_properDivisors.mpr ⟨hdiv,hlt⟩))

/-- Primitive abundant numbers with a common cofactor of their powers of three coincide. -/
theorem primitive_abundant_same_cofactor {n N m a b : ℕ}
    (hnEq : n=3^a*m) (hNEq : N=3^b*m)
    (hn : n.Abundant) (hN : N.Abundant)
    (hprimn : ∀ d ∈ n.properDivisors, d.Deficient)
    (hprimN : ∀ d ∈ N.properDivisors, d.Deficient) : n=N := by
  rcases le_total a b with h | h
  · have hdiv : n ∣ N := by
      rw [hnEq,hNEq]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 3 h) m
    exact abundant_dvd_primitive_eq hn hN hprimN hdiv
  · have hdiv : N ∣ n := by
      rw [hnEq,hNEq]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 3 h) m
    exact (abundant_dvd_primitive_eq hN hn hprimn hdiv).symm

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem window_of_small_cofactor {n : ℕ} (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 17≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs)
    (hsmall : number xs < 7743524375140) :
    Window (number xs) (divisorSum xs) := by
  let a := n.factorization 3
  have a17 : 17≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have bp : 43046721≤3^(a-1) := by
    exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 16≤a-1)
  obtain ⟨c,hc⟩ : ∃ c,3^(a-1)=43046721+c := ⟨3^(a-1)-43046721,by omega⟩
  have upper : 129140162*divisorSum xs<172186884*number xs := by
    have eq := congrArg (fun z => z*divisorSum xs) gp
    rw [hc] at eq deficient
    have m := Nat.mul_le_mul_left c low.le
    nlinarith
  exact ⟨mp,hsmall,low,upper⟩

/-- No absolute upper bound on n is required for the three-value classification. -/
theorem classification_of_classifier
    (classify : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5 ≤ xs.length →
      Window (number xs) (divisorSum xs) → number xs ∈ exceptionCofactors)
    {n q : ℕ} (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q)
    (hsmall : n / 3^(n.factorization 3) < 7743524375140) :
    n = 588559703517797997645 ∨ n = 746118080608592159775 ∨
      n = 8777178125762635070955 := by
  have np : n ≠ 0 := abundant.pos.ne'
  have three : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization np).mpr (by omega)
  obtain ⟨xs, coords, hfive⟩ := primeCoordinates_three odd three
  have len : 5 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons] at h
    omega
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have hm : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact largest x.1 (mem_primeCoordinates.mp hm).1
  have q3 : 3 < q := by
    cases xs with
    | nil => simp at len
    | cons x ys =>
      have h5 := hfive x (by simp)
      have hq := xmax x (by simp)
      omega
  have qmem : (q, n.factorization q) ∈ xs := by
    have hm : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np).mpr (by omega), np⟩, rfl⟩
    rw [coords] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · have h := congrArg Prod.fst hm
      change q = 3 at h
      omega
    · exact hm
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have rep := lastRepeated_of_max sorted qmem xmax repeated
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have hm : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos hm).1, primeCoordinates_odd odd hm,
      (primeCoordinates_prime_pos hm).2⟩) sorted
  have nEq : n = 3^(n.factorization 3)*number xs := by
    have h := primeCoordinates_prod (n := n) np
    change number (primeCoordinates n) = n at h
    rw [coords, number_cons] at h
    exact h.symm
  have hc : n / 3^(n.factorization 3) = number xs := by
    calc
      n / 3^(n.factorization 3) =
          (3^(n.factorization 3)*number xs) / 3^(n.factorization 3) :=
        congrArg (fun z : ℕ => z / 3^(n.factorization 3)) nEq
      _ = number xs := Nat.mul_div_cancel_left _ (pow_pos (by decide : 0<3) _)
  have hsmall' : number xs < 7743524375140 := by rw [←hc]; exact hsmall
  have hm := classify xs tail rep len
    (window_of_small_cofactor odd abundant primitive exp3 coords hsmall')
  simp only [exceptionCofactors, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm
  · rw [hm] at nEq
    exact Or.inl (primitive_abundant_same_cofactor nEq
      (show 588559703517797997645 = 3^17*4557526410415 by norm_num)
      abundant OddHighExponent.Boundary.abundant_one
      primitive OddHighExponent.Boundary.primitive_one)
  · rw [hm] at nEq
    exact Or.inr (Or.inl (primitive_abundant_same_cofactor nEq
      (show 746118080608592159775 = 3^17*5777583543925 by norm_num)
      abundant OddHighExponent.Boundary.abundant_two
      primitive OddHighExponent.Boundary.primitive_two))
  · rw [hm] at nEq
    exact Or.inr (Or.inr (primitive_abundant_same_cofactor nEq
      (show 8777178125762635070955 = 3^19*7551810306865 by norm_num)
      abundant OddHighExponent.Boundary19.abundant_three
      primitive OddHighExponent.Boundary19.primitive_three))

/-- The sharp three-free-cofactor lower bound when the valuation is at least 18. -/
theorem cofactor_lower_bound_of_classifier
    (classify : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5 ≤ xs.length →
      Window (number xs) (divisorSum xs) → number xs ∈ exceptionCofactors)
    {n q : ℕ} (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7551810306865 ≤ n / 3^(n.factorization 3) := by
  by_contra! hbad
  have hsmall : n / 3^(n.factorization 3) < 7743524375140 := by omega
  obtain h | h | h := classification_of_classifier classify odd abundant primitive many
    (by omega) hq largest repeated hsmall
  · subst n
    have hv := OddHighExponent.Boundary.boundary_example_one.2.2.2.2.1
    omega
  · subst n
    have hv := OddHighExponent.Boundary.boundary_example_two.2.2.2.2.1
    omega
  · subst n
    have hv := OddHighExponent.Boundary19.boundary_example_three.2.2.2.2.1
    norm_num [hv] at hbad

/-- Outside valuation 19, the stronger full search-cap bound applies. -/
theorem cofactor_cap_of_classifier
    (classify : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5 ≤ xs.length →
      Window (number xs) (divisorSum xs) → number xs ∈ exceptionCofactors)
    {n q : ℕ} (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hne : n.factorization 3 ≠ 19) (hq : q.Prime)
    (largest : ∀ p ∈ n.primeFactors, p ≤ q) (repeated : 2 ≤ n.factorization q) :
    7743524375140 ≤ n / 3^(n.factorization 3) := by
  by_contra! hbad
  obtain h | h | h := classification_of_classifier classify odd abundant primitive many
    (by omega) hq largest repeated hbad
  · subst n
    have hv := OddHighExponent.Boundary.boundary_example_one.2.2.2.2.1
    omega
  · subst n
    have hv := OddHighExponent.Boundary.boundary_example_two.2.2.2.2.1
    omega
  · subst n
    have hv := OddHighExponent.Boundary19.boundary_example_three.2.2.2.2.1
    exact hne hv

/-- All three exceptional primitive abundant numbers are pseudoperfect. -/
theorem weird_cofactor_cap_of_classifier
    (classify : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5 ≤ xs.length →
      Window (number xs) (divisorSum xs) → number xs ∈ exceptionCofactors)
    {n q : ℕ} (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7743524375140 ≤ n / 3^(n.factorization 3) := by
  by_contra! hsmall
  obtain h | h | h := classification_of_classifier classify odd hw.1 primitive many
    exp3 hq largest repeated hsmall
  · subst n
    exact OddHighExponent.Boundary.not_weird_one hw
  · subst n
    exact OddHighExponent.Boundary.not_weird_two hw
  · subst n
    exact OddHighExponent.Boundary19.not_weird_three hw

/-- A lower bound for the three-free cofactor gives the corresponding size bound. -/
theorem size_bound_of_cofactor_bound {n C : ℕ}
    (h : C ≤ n / 3^(n.factorization 3)) : C * 3^(n.factorization 3) ≤ n := by
  calc
    C * 3^(n.factorization 3) ≤ (n / 3^(n.factorization 3))*3^(n.factorization 3) :=
      Nat.mul_le_mul_right _ h
    _ = n := Nat.div_mul_cancel (Nat.ordProj_dvd n 3)

end OddValuation17.Unbounded
