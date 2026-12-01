/-
A valuation-sensitive size bound from the certified cofactor exclusion.
Prepared for Maurizio Parton (@parton69), with ChatGPT (GPT-6 Astra Pro), 2026-11-30.
This reuses the completed exponent-18 certificate; no further finite search.
Released under Apache-2.0.
-/
import OddHighExponent

namespace OddHighExponent.SizeBound
open OddHighExponent Finset
set_option maxHeartbeats 4000000

/-- The exponent-18 abundance window only requires a bound on the 3-free cofactor. -/
theorem admissible_of_cofactor_bound {n : ℕ}
    (hn : n < 3 ^ n.factorization 3 * 2581174791714)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 18≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    Admissible (number xs) (divisorSum xs) := by
  let a := n.factorization 3
  have a18 : 18≤a := hexp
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
  have bp : 129140163≤3^(a-1) := by
    exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 17≤a-1)
  obtain ⟨c,hc⟩ : ∃ c,3^(a-1)=129140163+c := ⟨3^(a-1)-129140163,by omega⟩
  have upper : 387420488*divisorSum xs<516560652*number xs := by
    have eq := congrArg (fun z => z*divisorSum xs) gp
    rw [hc] at eq deficient
    have m := Nat.mul_le_mul_left c low.le
    nlinarith
  have mBound : number xs < 2581174791714 := by
    have hn' : 3 ^ a * number xs < 3 ^ a * 2581174791714 := by
      exact nEq.symm.trans_lt hn
    exact Nat.lt_of_mul_lt_mul_left hn'
  exact ⟨mp, mBound, low, upper⟩

/-- The full power of three gives an unconditional size lower bound in this structural class. -/
theorem cofactor_lower_bound {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    2581174791714 * 3 ^ n.factorization 3 ≤ n := by
  by_contra! bound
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
  exact cofactor_impossible xs tail rep len
    (admissible_of_cofactor_bound (by simpa only [mul_comm] using bound)
      abundant primitive exp3 coords)


/-- A fixed valuation lower bound gives a correspondingly larger excluded range. -/
theorem no_below_scaled_bound {n q A : ℕ} (hA : 18 ≤ A)
    (bound : n < 2581174791714 * 3 ^ A)
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : A ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : False := by
  have lower := cofactor_lower_bound odd abundant primitive many (hA.trans exp3)
    hq largest repeated
  have powers : 3 ^ A ≤ 3 ^ n.factorization 3 :=
    Nat.pow_le_pow_right (by decide : 0 < 3) exp3
  have scaled := Nat.mul_le_mul_left 2581174791714 powers
  exact (not_lt_of_ge (scaled.trans lower)) bound

/-- At valuation at least twenty, the same structural class is absent below 9·10^21. -/
theorem no_below_nine_times_10_pow21 {n q : ℕ}
    (bound : n < 9 * 10 ^ 21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 20 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : False := by
  apply no_below_scaled_bound (A := 20) (by norm_num) _ odd abundant primitive
    many exp3 hq largest repeated
  norm_num at bound ⊢
  omega

end OddHighExponent.SizeBound
