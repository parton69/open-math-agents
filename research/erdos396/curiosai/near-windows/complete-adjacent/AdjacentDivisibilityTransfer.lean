import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace OMA.AdjacentDivisibilityTransfer

/-- Local divisibility at the two consecutive central binomials gives all the
required powers together at the upper endpoint. -/
theorem paid_powers_at_upper {m A B : ℕ}
    (hm : m ^ A ∣ m.centralBinom)
    (hn : (m + 1) ^ B ∣ (m + 1).centralBinom) :
    m ^ A * (m + 1) ^ B ∣ (m + 1).centralBinom := by
  have hc : Nat.Coprime m (m + 1) := by simp [Nat.coprime_self_add_right]
  have hcp : Nat.Coprime (m ^ A) (m + 1) := Nat.Coprime.pow_left A hc
  have hnext : m ^ A ∣ (m + 1) * (m + 1).centralBinom := by
    rw [Nat.succ_mul_centralBinom_succ]
    exact dvd_mul_of_dvd_right hm _
  exact (Nat.Coprime.pow_right B hcp).mul_dvd_of_dvd_of_dvd
    (hcp.dvd_of_dvd_mul_left hnext) hn

/-- The target's falling factorial at length two. -/
theorem paid_pair_target {m : ℕ} (hm : m ∣ m.centralBinom)
    (hn : m + 1 ∣ (m + 1).centralBinom) :
    (m + 1).descFactorial 2 ∣ (m + 1).centralBinom := by
  have h := paid_powers_at_upper (A := 1) (B := 1) (by simpa using hm) (by simpa using hn)
  simpa [Nat.succ_descFactorial_succ, Nat.mul_comm] using h

/-- Looking at the lower endpoint gains one entire power of the future
factor, up to the absolute multiplier two. -/
theorem paid_powers_at_twice_lower {m A B : ℕ}
    (hm : m ^ A ∣ m.centralBinom)
    (hn : (m + 1) ^ B ∣ (m + 1).centralBinom) :
    m ^ A * (m + 1) ^ (B + 1) ∣ 2 * m.centralBinom := by
  have hc : Nat.Coprime m (m + 1) := by simp [Nat.coprime_self_add_right]
  have hs : Nat.Coprime (m + 1) (2 * m + 1) := by
    rw [show 2 * m + 1 = m + (m + 1) by omega, Nat.coprime_add_self_right]
    exact hc.symm
  have hwhole : (m + 1) ^ (B + 1) ∣ (m + 1) * (m + 1).centralBinom := by
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul_left (m + 1) hn
  rw [Nat.succ_mul_centralBinom_succ] at hwhole
  have hshape : (m + 1) ^ (B + 1) ∣ (2 * m + 1) * (2 * m.centralBinom) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hwhole
  exact (Nat.Coprime.pow_left A (Nat.Coprime.pow_right (B + 1) hc)).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right hm 2) ((Nat.Coprime.pow_left (B + 1) hs).dvd_of_dvd_mul_left hshape)

end OMA.AdjacentDivisibilityTransfer

#print axioms OMA.AdjacentDivisibilityTransfer.paid_powers_at_upper
#print axioms OMA.AdjacentDivisibilityTransfer.paid_pair_target
#print axioms OMA.AdjacentDivisibilityTransfer.paid_powers_at_twice_lower
