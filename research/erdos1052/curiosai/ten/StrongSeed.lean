import TenTables
import StrongVerify

/-! Verified insertion of the even component at any of the admissible prefixes. -/
namespace OMA.ComponentSearch

def checkStrongSeed (s : PrefixState) (a : ℕ) (ps bs : List ℕ)
    (guess : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  let z:=2^a
  let g:=(s.num*z).gcd (s.den*(z+1))
  let P:=s.num*z/g
  let Q:=s.den*(z+1)/g
  let used:=s.used++[2]
  if earlyEven 6 P Q used.prod then true
  else blockOverflow 6 Q bs || strongReject guess 6 s.lo P Q used ps

private theorem prefix_valid {s : PrefixState} (hm : s∈tenStates) :
    0<s.den ∧ 0<s.num ∧ primeList s.used ∧ ∀p, p.Prime → p∣s.num → p∈s.used := by
  have hall : tenStates.all (fun r => decide (0<r.den ∧ 0<r.num) &&
      r.used.all (fun p => decide p.Prime) && r.num.primeFactorsList.all (fun p => decide (p∈r.used))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall s hm
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,fun p hp hd => h.2 p ?_⟩
  exact (Nat.mem_primeFactorsList_iff_dvd (Nat.ne_of_gt h.1.1.2) hp).mpr hd

theorem checkStrongSeed_false {s : PrefixState} {xs ps bs : List ℕ} {a : ℕ}
    {guess : ℕ → ℕ → ℕ → ℕ → ℕ} (hs : s∈tenStates)
    (ht : s.tracks 512 7 xs) (hz : 2^a∈xs) (ha : 0<a) (hps : primeList ps) :
    checkStrongSeed s a ps bs guess = false := by
  let z:=2^a
  let g:=(s.num*z).gcd (s.den*(z+1))
  obtain ⟨hden,_,hused,hnum⟩ := prefix_valid hs
  have hg := Nat.gcd_pos_of_pos_right (s.num*z) (Nat.mul_pos hden (Nat.succ_pos z))
  have hbase : z.minFac=2 := Nat.prime_two.pow_minFac ha.ne'
  have hnew : Tail 6 s.lo (s.num*z/g) (s.den*(z+1)/g) (s.used++[2]) (xs.erase z) := by
    simpa only [hbase] using tail_remove_reduced ht.1 (show z∈xs from hz) hden
  have hp := Nat.mul_pos hden (Nat.succ_pos z)
  have hq := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right (s.num*z) _)) hg
  have hc := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hu : primeList (s.used++[2]) := by
    intro p hm; rcases List.mem_append.mp hm with hm|hm
    · exact hused p hm
    · simpa only [List.mem_singleton.mp hm] using Nat.prime_two
  have hh : 2∈s.used++[2] := by simp
  have hP (p : ℕ) (hpr : p.Prime) (hd : p∣s.num*z/g) : p∈s.used++[2] := by
    rcases hpr.dvd_mul.mp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) with hx|hx
    · exact List.mem_append_left _ (hnum p hpr hx)
    · have h := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hx)
      simp [h]
  have he : earlyEven 6 (s.num*z/g) (s.den*(z+1)/g) (s.used++[2]).prod=false := by
    cases hy : xs.erase z with
    | nil => have hl:=hnew.length_eq; simp [hy] at hl
    | cons w ws =>
      rw [hy] at hnew
      exact earlyEven_false hnew hc hq hu hh
  have hb := blockOverflow_false (ds:=bs) hnew hc
  have hj := strongReject_sound (guess:=guess) hnew hq hc hh hu hps hP
  simpa only [checkStrongSeed,he,Bool.false_eq_true,↓reduceIte,hb,Bool.false_or,z,g] using hj

def strongCase (s : PrefixState) (a : ℕ) := checkStrongSeed s a (tenGoodSeeds s a) (tenBlocks s a) tenGuess

def StrongRange (s : PrefixState) (lo hi : ℕ) := ∀a, lo≤a → a < hi → strongCase s a=true

theorem strongRange_of_all {s : PrefixState} {lo hi : ℕ}
    (h : (List.range' lo (hi-lo)).all (strongCase s)=true) : StrongRange s lo hi := by
  intro a ha hb
  exact List.all_eq_true.mp h a (List.mem_range'_1.mpr ⟨ha,by omega⟩)

theorem strongRange_join {s : PrefixState} {lo mid hi : ℕ}
    (h1 : StrongRange s lo mid) (h2 : StrongRange s mid hi) : StrongRange s lo hi := by
  intro a ha hb
  by_cases h : a < mid
  · exact h1 a ha h
  · exact h2 a (by omega) hb

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.checkStrongSeed_false
