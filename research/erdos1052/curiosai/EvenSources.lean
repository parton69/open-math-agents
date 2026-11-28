import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! Order witnesses for powers of primes dividing the exceptional odd exponent in the
three-simple, even two-adic valuation branch. -/

namespace OMA.EvenSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem primitive_successor {b d : ℕ} (hb : b % 3 = 2) (hd : d.Prime) (ho : Odd d)
    (hd3 : d % 3 = 2) (hcop : ¬ d ∣ b + 1) (j : ℕ) :
    ∃ r, r.Prime ∧ r % 3 = 2 ∧ r ∣ 1 + b ^ d ^ (j+1) ∧
      orderOf (-(b : ZMod r)) = d ^ (j+1) := by
  let x := b ^ d ^ j
  have h3x : 3 ∣ x + 1 :=
    (by omega : 3 ∣ b + 1).trans (by simpa [x] using (ho.pow (n := j)).nat_add_dvd_pow_add_pow b 1)
  obtain ⟨Q, hQ, hc⟩ := exists_quot_mod (z := x) ho
  have hQ3 : Q % 3 = 2 := by
    calc Q % 3 = d % 3 := (show Q ≡ d [MOD x+1] from hc).of_dvd h3x
         _ = 2 := hd3
  obtain ⟨r, hr, hrQ, hr3⟩ := exists_prime_mod3 Q hQ3
  have hdiv : r ∣ 1 + b ^ d ^ (j+1) := by
    rw [pow_succ d, pow_mul]
    exact hQ ▸ dvd_mul_of_dvd_right hrQ _
  have hprev : ¬ r ∣ 1 + b ^ d ^ j := by
    intro hprev
    have hrx : r ∣ x+1 := by simpa [x, add_comm] using hprev
    have heq : Q ≡ d [MOD r] := (show Q ≡ d [MOD x+1] from hc).of_dvd hrx
    have hrd := (Nat.prime_dvd_prime_iff_eq hr hd).mp ((heq.dvd_iff (dvd_refl r)).mp hrQ)
    subst r
    let : Fact d.Prime := ⟨hd⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hrx
    have hz' : (b : ZMod d) + 1 = 0 := by simpa [x] using hz
    exact hcop ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hz'))
  let : Fact d.Prime := ⟨hd⟩
  have link (k : ℕ) : (-(b : ZMod r)) ^ d ^ k = 1 ↔ r ∣ 1 + b ^ d ^ k := by
    rw [(ho.pow).neg_pow, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  exact ⟨r, hr, hr3, hdiv, orderOf_eq_prime_pow (fun h => hprev ((link j).mp h))
    ((link (j+1)).mpr hdiv)⟩

theorem repeated_prime_of_power {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) {q : ℕ}
    (hq : q ∈ n.primeFactors) (hq3 : q % 3 = 2) (ho : Odd (n.factorization q))
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    {d j : ℕ} (hd : d.Prime) (hd3 : d % 3 = 2) (hcop : ¬ d ∣ q+1)
    (hpow : d^(j+1) ∣ n.factorization q) :
    ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d ^ (j+1) ∧
      orderOf (-(q : ZMod r)) = d ^ (j+1) := by
  have hod := ho.of_dvd_nat ((dvd_pow_self d (by omega : j+1 ≠ 0)).trans hpow)
  obtain ⟨r, hr, hr3, hrd, hord⟩ := primitive_successor hq3 hd hod hd3 hcop j
  obtain ⟨k, hk⟩ := hpow
  have hok : Odd k := ho.of_dvd_nat (hk ▸ dvd_mul_left _ _)
  have hpos := pow_ne_zero (j+1) hd.ne_zero
  have hdb : r ∣ 1 + q ^ n.factorization q := hrd.trans (by
    rw [hk, pow_mul, add_comm 1, add_comm 1]
    simpa using hok.nat_add_dvd_pow_add_pow (q ^ d ^ (j+1)) 1)
  have hrq : r ≠ q := by
    rintro rfl
    have hA := dvd_pow_self r hpos
    have hB : r ∣ r ^ d ^ (j+1) + 1 := by simpa [add_comm] using hrd
    exact hr.not_dvd_one ((Nat.dvd_add_right hA).mp hB)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hy : (- (q : ZMod 2)) = 0 ∨ (- (q : ZMod 2)) = 1 := by
      exact (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) _
    rcases hy with hy | hy <;> simp [hy] at hord <;> have := hd.one_lt <;> have := Nat.one_lt_pow (n := j+1) (by omega) hd.one_lt <;> omega
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn hq hdb)
  have hpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hodd : n.factorization r % 2 ≠ 1 := fun h => hrq (unique r hpf hr3 h)
  have hposr := fact_pos hpf
  exact ⟨r, (hs r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,
    hrq, hr3, hrd, hord⟩

/-- Distinct prime powers require distinct suppliers, excluding the source itself. -/
theorem support_budget {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) {q : ℕ}
    (hq : q ∈ n.primeFactors) (hq3 : q % 3 = 2) (ho : Odd (n.factorization q))
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    {D : Finset ℕ} (hD : ∀ x ∈ D, ∃ d j : ℕ, d.Prime ∧ d % 3 = 2 ∧
      (¬ d ∣ q+1) ∧ x = d^(j+1) ∧ x ∣ n.factorization q) :
    D.card ≤ ((S.erase q).filter (fun r => r % 3 = 2 ∧ ¬ r ∣ q+1)).card := by
  classical
  refine (Finset.card_le_card (t := ((S.erase q).filter (fun r => r % 3 = 2 ∧ ¬ r ∣ q+1)).image
    (fun r => orderOf (-(q : ZMod r)))) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨d,j,hd,hd3,hcop,rfl,hdiv⟩ := hD x hx
  obtain ⟨r,hr,hrq,hr3,_,hord⟩ := repeated_prime_of_power hn hs hq hq3 ho unique hd hd3 hcop hdiv
  have hnew : ¬ r ∣ q+1 := by
    intro hdiv
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    have h1 : -(q : ZMod r) = 1 := by linear_combination -hz
    rw [h1, orderOf_one] at hord
    exact (Nat.one_lt_pow (n := j+1) (by omega) hd.one_lt).ne hord
  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq,hr⟩,hr3,hnew⟩, hord⟩

/-- When the prime already divides q+1, its multiplicity in the exponent consumes
the same additional multiplicity in the balanced integer. -/
theorem exceptional_valuation {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (ho : Odd (n.factorization q))
    (hd : d.Prime) (hdodd : Odd d) (hdiv : d ∣ q+1) :
    padicValNat d (q+1) + padicValNat d (n.factorization q) ≤ n.factorization d := by
  let : Fact d.Prime := ⟨hd⟩
  have hnot : ¬ d ∣ q := fun h => hd.not_dvd_one ((Nat.dvd_add_right h).mp hdiv)
  have hlte := padicValNat.pow_add_pow hdodd hdiv hnot ho
  simp only [one_pow] at hlte
  rw [← hlte, ← Nat.factorization_def _ hd]
  have hsrc : q ^ n.factorization q + 1 ∣ 2 * n :=
    dvd_two_mul_of_src hn hq (by simp [add_comm])
  have hle := (Nat.factorization_le_iff_dvd (by positivity) (by have := hn.2; positivity)).mpr hsrc d
  have hd2 : d ≠ 2 := by intro he; subst d; exact (by decide : ¬ Odd 2) hdodd
  simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Nat.prime_two.factorization,
    Finsupp.single_apply, Ne.symm hd2] using hle

end OMA.EvenSources
