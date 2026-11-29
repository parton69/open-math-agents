import EventualShape

/-! An explicit size bound obtained from the two forced prime-power components. -/
namespace OMA.UnitaryForest.Base10

set_option maxRecDepth 8192 in
theorem decimal_size {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n%16=8)
    (hev : Even (n.factorization 257)) (d5 : 5∣n) : 10^1265972≤n := by
  have h2 := valuation_lower_bound hn hs ha hev d5
  have hz : Nat.Prime 257 := by norm_num
  have hp := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 257).mpr rfl).2.2
  have e := Nat.le_of_dvd (by omega : 0<n.factorization 257) (pow19_dvd hn hs ha hev d5)
  have l : 2^8216∣n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (by simpa only [Nat.factorization_def n Nat.prime_two] using h2)
  have r : 257^524288∣n := (hz.pow_dvd_iff_le_factorization hn.2.ne').mpr e
  have c : Nat.Coprime (2^8216) (257^524288) := ((by decide : Nat.Coprime 2 257).pow_left _).pow_right _
  exact (by decide +kernel : (10:ℕ)^1265972≤2^8216*257^524288).trans
    (Nat.le_of_dvd hn.2 (c.mul_dvd_of_dvd_of_dvd l r))

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.decimal_size
