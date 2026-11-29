import Orbit
import FermatPrimes
namespace OMA.Fermat257
open OMA.FermatPrimes

private theorem no_11 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^11*(2*m+1)) : False := by
  have w114689 := s.start 114689 prime_114689 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w5 := s.next 5 prime_5 (by decide) (by decide) 114689 w114689 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 5 w5 114689 w114689 (by decide) (by decide)
  exact (by decide : (5:ℕ) ≠ 114689) h

private theorem no_12 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^12*(2*m+1)) : False := by
  have w319489 := s.start 319489 prime_319489 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w5 := s.next 5 prime_5 (by decide) (by decide) 319489 w319489 (by decide)
  have w743 := s.next 743 prime_743 (by decide) (by decide) 319489 w319489 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 743 w743 5 w5 (by decide) (by decide)
  exact (by decide : (743:ℕ) ≠ 5) h

private theorem no_13 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^13*(2*m+1)) : False := by
  have w124665857 := s.start 124665857 prime_124665857 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  exact s.square 3 prime_3 (by decide) (by decide) 124665857 w124665857 (by decide)

private theorem no_14 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^14*(2*m+1)) : False := by
  have w163841 := s.start 163841 prime_163841 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w47 := s.next 47 prime_47 (by decide) (by decide) 163841 w163841 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 47 w47 163841 w163841 (by decide) (by decide)
  exact (by decide : (47:ℕ) ≠ 163841) h

private theorem no_15 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^15*(2*m+1)) : False := by
  have w11272193 := s.start 11272193 prime_11272193 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  exact s.square 3 prime_3 (by decide) (by decide) 11272193 w11272193 (by decide)

private theorem no_16 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^16*(2*m+1)) : False := by
  have w786433 := s.start 786433 prime_786433 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w35747 := s.next 35747 prime_35747 (by decide) (by decide) 786433 w786433 (by decide)
  exact s.square 3 prime_3 (by decide) (by decide) 35747 w35747 (by decide)

private theorem no_17 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^17*(2*m+1)) : False := by
  have w409993217 := s.start 409993217 prime_409993217 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  exact s.square 3 prime_3 (by decide) (by decide) 409993217 w409993217 (by decide)

private theorem no_18 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^18*(2*m+1)) : False := by
  have w26214401 := s.start 26214401 prime_26214401 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w137 := s.next 137 prime_137 (by decide) (by decide) 26214401 w26214401 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 137 w137 26214401 w26214401 (by decide) (by decide)
  exact (by decide : (137:ℕ) ≠ 26214401) h

private theorem no_20 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^20*(2*m+1)) : False := by
  have w715128833 := s.start 715128833 prime_715128833 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  exact s.square 7 prime_7 (by decide) (by decide) 715128833 w715128833 (by decide)

private theorem no_21 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^21*(2*m+1)) : False := by
  have w10410262529 := s.start 10410262529 prime_10410262529 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w5 := s.next 5 prime_5 (by decide) (by decide) 10410262529 w10410262529 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 5 w5 10410262529 w10410262529 (by decide) (by decide)
  exact (by decide : (5:ℕ) ≠ 10410262529) h

private theorem no_24 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^24*(2*m+1)) : False := by
  have w2717908993 := s.start 2717908993 prime_2717908993 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w4793 := s.next 4793 prime_4793 (by decide) (by decide) 2717908993 w2717908993 (by decide)
  have w281 := s.next 281 prime_281 (by decide) (by decide) 2717908993 w2717908993 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 4793 w4793 281 w281 (by decide) (by decide)
  exact (by decide : (4793:ℕ) ≠ 281) h

private theorem no_28 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^28*(2*m+1)) : False := by
  have w66035122177 := s.start 66035122177 prime_66035122177 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w613 := s.next 613 prime_613 (by decide) (by decide) 66035122177 w66035122177 (by decide)
  have w53862253 := s.next 53862253 prime_53862253 (by decide) (by decide) 66035122177 w66035122177 (by decide)
  have w307 := s.next 307 prime_307 (by decide) (by decide) 613 w613 (by decide)
  have w7417 := s.next 7417 prime_7417 (by decide) (by decide) 53862253 w53862253 (by decide)
  have w3709 := s.next 3709 prime_3709 (by decide) (by decide) 7417 w7417 (by decide)
  have h := s.unique 7 prime_7 (by decide) (by decide) 3709 w3709 307 w307 (by decide) (by decide)
  exact (by decide : (3709:ℕ) ≠ 307) h

private theorem no_36 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^36*(2*m+1)) : False := by
  have w762236435955713 := s.start 762236435955713 prime_762236435955713 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w6211 := s.next 6211 prime_6211 (by decide) (by decide) 762236435955713 w762236435955713 (by decide)
  have w1553 := s.next 1553 prime_1553 (by decide) (by decide) 6211 w6211 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 1553 w1553 762236435955713 w762236435955713 (by decide) (by decide)
  exact (by decide : (1553:ℕ) ≠ 762236435955713) h

private theorem no_42 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^42*(2*m+1)) : False := by
  have w79164837199873 := s.start 79164837199873 prime_79164837199873 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w39582418599937 := s.next 39582418599937 prime_39582418599937 (by decide) (by decide) 79164837199873 w79164837199873 (by decide)
  have w163 := s.next 163 prime_163 (by decide) (by decide) 39582418599937 w39582418599937 (by decide)
  have w121418461963 := s.next 121418461963 prime_121418461963 (by decide) (by decide) 39582418599937 w39582418599937 (by decide)
  have w41 := s.next 41 prime_41 (by decide) (by decide) 163 w163 (by decide)
  have w29 := s.next 29 prime_29 (by decide) (by decide) 121418461963 w121418461963 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 29 w29 41 w41 (by decide) (by decide)
  exact (by decide : (29:ℕ) ≠ 41) h

private theorem no_43 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^43*(2*m+1)) : False := by
  have w474989023199233 := s.start 474989023199233 prime_474989023199233 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w101 := s.next 101 prime_101 (by decide) (by decide) 474989023199233 w474989023199233 (by decide)
  have w317 := s.next 317 prime_317 (by decide) (by decide) 474989023199233 w474989023199233 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 317 w317 101 w101 (by decide) (by decide)
  exact (by decide : (317:ℕ) ≠ 101) h

private theorem no_45 {e m : ℕ} {P : Finset ℕ} (s : System e P)
    (he : e=2^45*(2*m+1)) : False := by
  have w342625415401046017 := s.start 342625415401046017 prime_342625415401046017 (by decide) (by decide) (root_dvd (by decide +kernel) he)
  have w11923211009 := s.next 11923211009 prime_11923211009 (by decide) (by decide) 342625415401046017 w342625415401046017 (by decide)
  have w235541 := s.next 235541 prime_235541 (by decide) (by decide) 342625415401046017 w342625415401046017 (by decide)
  have h := s.unique 3 prime_3 (by decide) (by decide) 11923211009 w11923211009 235541 w235541 (by decide) (by decide)
  exact (by decide : (11923211009:ℕ) ≠ 235541) h

/-- The repeated component cannot have any of the listed exact dyadic exponents,
even if the two-adic exponent of n is unrestricted. -/
theorem excluded_dyadic_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (t m : ℕ) (ht : t ∈ [11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28, 36, 42, 43, 45]) : n.factorization 257 ≠ 2^t*(2*m+1) := by
  obtain ⟨P,s⟩ := system_of_unitary hn hs
  intro he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_11 s he
  · exact no_12 s he
  · exact no_13 s he
  · exact no_14 s he
  · exact no_15 s he
  · exact no_16 s he
  · exact no_17 s he
  · exact no_18 s he
  · exact no_20 s he
  · exact no_21 s he
  · exact no_24 s he
  · exact no_28 s he
  · exact no_36 s he
  · exact no_42 s he
  · exact no_43 s he
  · exact no_45 s he
end OMA.Fermat257
#print axioms OMA.Fermat257.excluded_dyadic_exponents
