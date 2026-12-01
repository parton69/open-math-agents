import OddHighExponent.Certificate064

namespace OddHighExponent

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

/-- There is no small cofactor in the abundance window forced by v₃≥18,
with at least five distinct odd prime factors and a repeated largest prime. -/
theorem cofactor_impossible (xs : Coordinates) (ht : TailFits 5 xs)
    (hl : LastRepeated xs) (hlen : 5≤xs.length) :
    ¬Admissible (number xs) (divisorSum xs) := by
  let r := xs.length
  have hr : xs.length=r := rfl
  have low : 5≤r := hlen
  by_cases high : 11≤r
  · have m := (tailMinimum_mono_length (p:=5) (by decide) high).trans
      (by simpa only [←hr] using tailMinimum_le_number ht hl)
    have cap : 2581174791714 ≤ number xs := by
      have val : 2581174791714≤tailMinimum 5 11 := by decide +kernel
      exact val.trans m
    intro h
    exact h.2.1.not_ge cap
  · have upper : r≤10 := by omega
    have cases : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
    rcases cases with h|h|h|h|h|h
    · simpa only [one_mul] using no_admissible5 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible6 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible7 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible8 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible9 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible10 xs (by decide) ht (hr.trans h) hl

end OddHighExponent


namespace OddHighExponent
open Finset
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddHighExponent

namespace OddHighExponent
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem admissible_of_high_three {n : ℕ} (hn : n<10^21) (_ho : Odd n)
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
  have powCap : 387420489≤3^a := Nat.pow_le_pow_right (by decide : 0<3) a18
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  exact ⟨mp,by norm_num at hn; omega,low,upper⟩

theorem high_three_repeated_largest_impossible
    (certificate : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5≤xs.length →
      ¬Admissible (number xs) (divisorSum xs))
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : 18≤b.factorization 3)
    (bound : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5<(b*q^(j+2)).primeFactors.card) : False := by
  let n := b*q^(j+2)
  change 5<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have ep : 18≤n.factorization 3 := exp3.trans
    (Nat.factorization_le_factorization_mul_left (pow_ne_zero _ hq.ne_zero) 3)
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : 2≤n.factorization q := by
    apply (hq.pow_dvd_iff_le_factorization np.ne').mp
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (show 2≤j+2 by omega)) b
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow h)).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have repeated :=  lastRepeated_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 5≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  exact certificate xs tail repeated len (admissible_of_high_three bound odd abundant primitive ep coords)

end OddHighExponent


namespace OddHighExponent

/-- No odd primitive abundant number below 10^21 has at least six distinct
prime factors, v₃ at least 18, and a repeated largest prime factor. -/
theorem no_odd_primitive_abundant_high_three {n q : ℕ}
    (bound : n < 10^21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : False := by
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
    (admissible_of_high_three bound odd abundant primitive exp3 coords)

end OddHighExponent
