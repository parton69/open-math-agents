import Tenth
import FermatExclusions
import FullUnitary

/-! Combined lower bounds for the five-divisor branch. The valuation sieve
extends ayutaz's initial obstructions with the certified minimal-forest
argument at level 10 and the CurioSAI Lab prime collisions at levels 11–18. -/
namespace OMA.UnitaryForest.Base10

private theorem upgrade {t e : ℕ} (h : 2^t∣e) (denied : ∀m, e≠2^t*(2*m+1)) :
    2^(t+1)∣e := by
  obtain ⟨u,hu⟩ := h
  have even : u%2=0 := by
    by_contra h
    have eq : u=2*(u/2)+1 := by omega
    exact denied (u/2) (hu.trans (congrArg (2^t*·) eq))
  refine ⟨u/2,?_⟩
  rw [hu,pow_succ,mul_assoc,show 2*(u/2)=u by omega]

set_option maxRecDepth 8192 in
theorem pow19_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n%16=8)
    (hev : Even (n.factorization 257)) (d5 : 5∣n) : 2^19∣n.factorization 257 := by
  let e := n.factorization 257
  have hcore := core_prefix hn hs ha hev d5
  have hp5 := hcore 5 (by decide)
  have hp19 := hcore 19 (by decide)
  have h9 : 2^9∣e := nine_dyadic hn hs hev hp5 hp19
  have h10 := upgrade h9 (fun m hm => by
    obtain ⟨C,start⟩ := system257 hn hs
    have seed := OMA.Fermat257.root_dvd (q:=40961) (by decide +kernel) hm
    have root := (start 40961 (by norm_num) (by decide) (by decide) seed).1
    have bad := C.unique 3 (by decide) (by decide) (by decide) 40961 root 5 hp5 (by decide) (by decide)
    omega)
  have h11 := upgrade h10 (fun m h => minimal_excludes_ten hn hs ha d5 (v:=2*m+1) ⟨m,rfl⟩ h)
  have h12 := upgrade h11 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 11 m (by decide))
  have h13 := upgrade h12 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 12 m (by decide))
  have h14 := upgrade h13 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 13 m (by decide))
  have h15 := upgrade h14 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 14 m (by decide))
  have h16 := upgrade h15 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 15 m (by decide))
  have h17 := upgrade h16 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 16 m (by decide))
  have h18 := upgrade h17 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 17 m (by decide))
  exact upgrade h18 (fun m => OMA.Fermat257.excluded_dyadic_exponents hn hs 18 m (by decide))

set_option maxRecDepth 8192 in
theorem valuation_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n%16=8)
    (hev : Even (n.factorization 257)) (d5 : 5∣n) : 8216≤padicValNat 2 n := by
  obtain ⟨F,G,d,C,hd,_,ht,band,_⟩ := full_unitary_allocation hn hs ha hev d5
  have hbig : 1025≤d := by
    by_contra! h
    exact stable_no_small C hd (by omega) (band (by omega)) (core_prefix hn hs ha hev d5)
  have ht' : (257^1025).log2 ≤ (257^d).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hbig)
  have num : (257^1025).log2=8205 := by decide +kernel
  omega

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.pow19_dvd
#print axioms OMA.UnitaryForest.Base10.valuation_lower_bound
