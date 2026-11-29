import Official424Standalone
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Cyclotomic successor collisions for the sole repeated odd prime three. -/
namespace OMA.CyclotomicCollisions
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
private theorem root_rules {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    ∃ S : Finset ℕ,
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S,c∣p+1 → c∈S) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → c∣2^(padicValNat 2 n)+1 → c∈S) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S,∀ r∈S,c∣p+1 → c∣r+1 → p=r) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → c∣1+3^(n.factorization 3) → c∈S) := by
  have h3n := ((hs 3).mpr rfl).2.2
  have h3:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans h3n,hn.2.ne'⟩
  have simple (p : ℕ) (hp : p∈n.primeFactors) (p2 : p≠2) (p3 : p≠3) : n.factorization p=1 := by
    have pr:=Nat.prime_of_mem_primeFactors hp
    have pos:=pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have no : ¬2≤n.factorization p := fun hh=>p3 ((hs p).mp ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr hh⟩)
    omega
  obtain ⟨hp,hb⟩:=kernel_balance_one hn h3 (by decide) simple
  have hkernel (c : ℕ) (pr : c.Prime) (d : c∣3^n.factorization 3) : c∈({3} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨next,seed,unique,_,_,_,oddSeed,_⟩:=facts hp hkernel hb
  refine ⟨_,fun c pr h2 h3=>next c pr h2 (by simpa using h3),?_,
    fun c pr h2 h3=>unique c pr h2 (by simpa using h3),fun c pr h2 h3=>oddSeed c pr h2 (by simpa using h3)⟩
  intro c pr h2 h3 d
  exact seed c pr h2 (by simpa using h3) (by simpa [Nat.factorization_def n Nat.prime_two] using d)

private theorem odd_index_factor {a d : ℕ} (hd : d≠0) (ha : a%(2*d)=d) :
    2^d+1∣2^a+1 := by
  have k:=Nat.mod_add_div a (2*d)
  rw [ha] at k
  have he : a=d*(2*(a/(2*d))+1) := by calc a = d+(2*d)*(a/(2*d)) := k.symm
                                      _ = _ := by ring
  rw [he,pow_mul]
  simpa using (show Odd (2*(a/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

/-- An odd multiple of 424 cannot be the binary exponent, for any valuation at three. -/
theorem exclude424 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    padicValNat 2 n%848≠424 := by
  intro hd
  obtain ⟨S,next,seed,uniq,_⟩:=root_rules hn hs
  let p : ℕ:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
  have pr : p.Prime := OMA.Official424.prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
  have hp:=seed p pr (by decide) (by decide) ((by decide +kernel : p∣2^424+1).trans (odd_index_factor (by decide) hd))
  have h1129:=next 1129 (by norm_num) (by decide) (by decide) p hp (by decide)
  have h113:=next 113 (by norm_num) (by decide) (by decide) 1129 h1129 (by decide)
  have h19:=next 19 (by norm_num) (by decide) (by decide) 113 h113 (by decide)
  exact (by decide : 1129≠19) (uniq 5 (by decide) (by decide) (by decide) 1129 h1129 19 h19 (by decide) (by decide))

/-- The 404 binary class and the seventh 3-adic source both force different
simple primes whose successors share 23. -/
theorem exclude404 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7) :
    padicValNat 2 n%808≠404 := by
  intro hd
  obtain ⟨S,next,seed,uniq,odd⟩:=root_rules hn hs
  let p : ℕ:=4126631533969610752526181761
  have pr : p.Prime := OMA.Official424.prime_4126631533969610752526181761
  have hp:=seed p pr (by decide) (by decide) ((by decide +kernel : p∣2^404+1).trans (odd_index_factor (by decide) hd))
  have h547:=odd 547 (by norm_num) (by decide) (by decide) (by rw [he];decide)
  have h137:=next 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  exact (by decide : p≠137) (uniq 23 (by decide) (by decide) (by decide) p hp 137 h137 (by decide) (by decide))

end OMA.CyclotomicCollisions
#print axioms OMA.CyclotomicCollisions.exclude404
#print axioms OMA.CyclotomicCollisions.exclude424
