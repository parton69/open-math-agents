namespace OddValuation17
open OddHighExponent Finset

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem window_of_high_three {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 17≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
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
  have powCap : 129140163≤3^a := Nat.pow_le_pow_right (by decide : 0<3) a17
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  exact ⟨mp,by norm_num at hn; omega,low,upper⟩

/-- The third window cofactor produces a deficient number at valuation 17. -/
theorem third_exception_deficient : (975242013973626118995 : ℕ).Deficient := by
  have valid : PrimeCoordinates
      [(3,17),(5,1),(11,1),(61,1),(643,1),(1871,2)] := by
    norm_num [PrimeCoordinates, List.pairwise_cons]
  change (number [(3,17),(5,1),(11,1),(61,1),(643,1),(1871,2)]).Deficient
  apply (deficient_iff_divisorSum_lt valid).mpr
  decide +kernel

/-- The only unfilled input is the precise finite cofactor classification. -/
theorem primitive_abundant_classification_of_classifier
    (classify : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5 ≤ xs.length →
      Window (number xs) (divisorSum xs) → number xs ∈ exceptionCofactors)
    {n q : ℕ} (bound : n < 10^21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    n = 588559703517797997645 ∨ n = 746118080608592159775 := by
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
  have hm := classify xs tail rep len
    (window_of_high_three bound odd abundant primitive exp3 coords)
  simp only [exceptionCofactors, Finset.mem_insert, Finset.mem_singleton] at hm
  have cofactor_lower : 4557526410415 ≤ number xs := by
    rcases hm with hm | hm | hm <;> omega
  have heq : n.factorization 3 = 17 := by
    by_contra hne
    have high : 18 ≤ n.factorization 3 := by omega
    have pow_lower : 387420489 ≤ 3^(n.factorization 3) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) high
    have lower := Nat.mul_le_mul pow_lower cofactor_lower
    rw [←nEq] at lower
    norm_num at bound lower
    omega
  rcases hm with hm | hm | hm
  · rw [heq,hm] at nEq
    norm_num at nEq
    exact Or.inl nEq
  · rw [heq,hm] at nEq
    norm_num at nEq
    exact Or.inr nEq
  · rw [heq,hm] at nEq
    norm_num at nEq
    subst n
    exact False.elim ((not_lt_of_gt abundant) third_exception_deficient)


/-- The factorized platform input supplies the largest-prime and valuation
hypotheses of the coordinate classification. -/
theorem factorized_classification_of_classifier
    (classify : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5 ≤ xs.length →
      Window (number xs) (divisorSum xs) → number xs ∈ exceptionCofactors)
    (b q j : ℕ) (h17 : 17 ≤ b.factorization 3)
    (hb : 1 < b) (hq : q.Prime)
    (hmax : ∀ p ∈ b.primeFactors, p < q)
    (bound : b*q^(j+2) < 10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d ∈ (b*q^(j+2)).properDivisors, d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    b*q^(j+2) = 588559703517797997645 ∨
    b*q^(j+2) = 746118080608592159775 := by
  have hb0 : b ≠ 0 := by omega
  have hn0 : b*q^(j+2) ≠ 0 := mul_ne_zero hb0 (pow_ne_zero _ hq.ne_zero)
  have exp3 : 17 ≤ (b*q^(j+2)).factorization 3 :=
    h17.trans (Nat.factorization_le_factorization_mul_left (pow_ne_zero _ hq.ne_zero) 3)
  have largest : ∀ p ∈ (b*q^(j+2)).primeFactors, p ≤ q := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hpd with hpb | hpq
    · exact (hmax p (Nat.mem_primeFactors.mpr ⟨hpp,hpb,hb0⟩)).le
    · have hdiv : p ∣ q := hpp.dvd_of_dvd_pow hpq
      exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hdiv)
  have repeated : 2 ≤ (b*q^(j+2)).factorization q := by
    have hpower : q^(j+2) ∣ b*q^(j+2) := dvd_mul_left _ _
    have h := (hq.pow_dvd_iff_le_factorization hn0).mp hpower
    omega
  exact primitive_abundant_classification_of_classifier classify bound odd abundant
    primitive many exp3 hq largest repeated

end OddValuation17
