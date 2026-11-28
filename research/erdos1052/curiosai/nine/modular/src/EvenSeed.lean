import EvenVerify
import Pluck
import NineCap

/-! Verify the remaining odd suffix after inserting its even component at any position. -/
namespace OMA.ComponentSearch

def seedReject (guess : ℕ → ℕ → ℕ → ℕ → ℕ) (q P Q a : ℕ) (hints : List ℕ) : Bool :=
  let z := 2^a
  let g := (P*z).gcd (Q*(z+1))
  evenReject guess 5 (q+1) (P*z/g) (Q*(z+1)/g) [3,5,7,q,2] hints

theorem seedReject_false {guess : ℕ → ℕ → ℕ → ℕ → ℕ} {q P Q a : ℕ} {xs hints : List ℕ}
    (ht : Tail 6 (q+1) P Q [3,5,7,q] xs) (hz : 2^a ∈ xs) (ha : 0<a)
    (hQ : 0<Q) (hq : q.Prime) (hh : primeList hints)
    (hP : ∀ p, p.Prime → p ∣ P → p ∈ [3,5,7,q]) :
    seedReject guess q P Q a hints = false := by
  let z := 2^a
  let g := (P*z).gcd (Q*(z+1))
  have hpos := Nat.mul_pos hQ (Nat.succ_pos z)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hpos
  have hbase : z.minFac=2 := Nat.prime_two.pow_minFac ha.ne'
  have hn : Tail 5 (q+1) (P*z/g) (Q*(z+1)/g) [3,5,7,q,2] (xs.erase z) := by
    simpa only [hbase,List.cons_append,List.nil_append] using tail_remove_reduced ht (show z∈xs from hz) hQ
  have hused : primeList [3,5,7,q,2] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> first | exact hq | decide
  apply evenReject_sound (xs := xs.erase z) hn
    (Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hg)
    (Nat.coprime_div_gcd_div_gcd hg).symm (by simp) hused hh
  intro p hp hd
  have hdiv := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  rcases hp.dvd_mul.mp hdiv with h1|h2
  · exact List.mem_append_left [2] (hP p hp h1)
  · have : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    simp [this]

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.seedReject_false
