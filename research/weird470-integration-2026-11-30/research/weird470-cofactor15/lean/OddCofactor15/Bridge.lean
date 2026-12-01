import OddCofactor15.Certificate
import OddCofactor15.Coordinates
namespace OddCofactor15
open OddHighExponent OddCofactor15.CoordinateFacts Finset

theorem cofactor_outside_impossible (xs : Coordinates) (ht : TailFits 5 xs)
    (hl : LastRepeated xs) (hlen : 5≤xs.length) :
    ¬Admissible (number xs) (divisorSum xs) := by
  let r := xs.length
  have hr : xs.length=r := rfl
  have low : 5≤r := hlen
  by_cases high : 10≤r
  · have m := (tailMinimum_mono_length (p:=5) (by decide) high).trans
      (by simpa only [←hr] using tailMinimum_le_number ht hl)
    have cap : 162668858035 ≤ number xs := by
      have val : 162668858035≤tailMinimum 5 10 := by decide +kernel
      exact val.trans m
    intro h
    exact h.1.2.1.not_ge cap
  · have upper : r≤9 := by omega
    have cases : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
    rcases cases with h|h|h|h|h
    · simpa only [one_mul] using no_admissible5 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible6 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible7 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible8 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible9 xs (by decide) ht (hr.trans h) hl



theorem cofactor_window_impossible (xs : Coordinates) (ht : TailFits 5 xs)
    (hl : LastRepeated xs) (hlen : 5 ≤ xs.length)
    (hw : Window (number xs) (divisorSum xs)) : False :=
  cofactor_outside_impossible xs ht hl hlen ⟨hw, by simp [exceptionCofactors]⟩

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem window_of_small_cofactor {n : ℕ} (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 15≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs)
    (hsmall : number xs < 162668858035) :
    Window (number xs) (divisorSum xs) := by
  let a := n.factorization 3
  have a15 : 15≤a := hexp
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
  have bp : 4782969≤3^(a-1) := by
    exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 14≤a-1)
  obtain ⟨c,hc⟩ : ∃ c,3^(a-1)=4782969+c := ⟨3^(a-1)-4782969,by omega⟩
  have upper : 14348906*divisorSum xs<19131876*number xs := by
    have eq := congrArg (fun z => z*divisorSum xs) gp
    rw [hc] at eq deficient
    have m := Nat.mul_le_mul_left c low.le
    nlinarith
  exact ⟨mp,hsmall,low,upper⟩

/-- A sharp cofactor lower bound in the high-valuation, repeated-largest-prime slice.
No upper bound on the integer n is assumed. -/
theorem cofactor_lower_bound {n q : ℕ} (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 15 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    162668858035 ≤ n / 3^(n.factorization 3) := by
  by_contra! hsmall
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
  have hsmall' : number xs < 162668858035 := by rw [←hc]; exact hsmall
  exact cofactor_window_impossible xs tail rep len
    (window_of_small_cofactor odd abundant primitive exp3 coords hsmall')

end OddCofactor15
