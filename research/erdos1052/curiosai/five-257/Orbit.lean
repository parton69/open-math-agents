import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! A simple odd component transmits divisors of its successor. Two successors
cannot consume the same odd prime distinct from the sole repeated prime 257. -/
namespace OMA.Fermat257

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)


structure System (e : ℕ) (P : Finset ℕ) : Prop where
  start : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1+257^e → q ∈ P
  next : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ r ∈ P, q ∣ r+1 → q ∈ P
  square : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ r ∈ P, ¬q*q ∣ r+1
  unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s

theorem system_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) :
    ∃ P, System (n.factorization 257) P := by
  have hz : Nat.Prime 257 := by norm_num
  have hd : 257 ∣ n := (dvd_pow_self 257 (by decide : 2 ≠ 0)).trans ((hs 257).mpr rfl).2.2
  have he (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hz' : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hz' ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  obtain ⟨hp, balance⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hd, hn.2.ne'⟩)
    (by decide) he
  have hK (p : ℕ) (hpr : p.Prime) (hd : p ∣ 257 ^ n.factorization 257) : p ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpr hz).mp (hpr.dvd_of_dvd_pow hd))
  obtain ⟨nxt,_,uniq,_,_,sq,sta,_⟩ := facts hp hK balance
  exact ⟨_,⟨fun q hq h2 h257 => sta q hq h2 (by simpa using h257),
    fun q hq h2 h257 => nxt q hq h2 (by simpa using h257),
    fun q hq h2 h257 => sq q hq h2 (by simpa using h257),
    fun q hq h2 h257 => uniq q hq h2 (by simpa using h257)⟩⟩

def squaring (q : ℕ) : ℕ → ℕ
  | 0 => 257 % q
  | t+1 => let x := squaring q t; x*x%q

theorem squaring_eq (q t : ℕ) : squaring q t = 257^(2^t)%q := by
  induction t with
  | zero => simp [squaring]
  | succ t ih =>
    rw [squaring,ih,Nat.mul_mod_mod,Nat.mod_mul_mod,pow_succ (2:ℕ),pow_mul,pow_two]

theorem root_dvd {q t e m : ℕ} (hres : (squaring q t+1)%q=0)
    (he : e=2^t*(2*m+1)) : q ∣ 1+257^e := by
  have hh : q ∣ 1+257^(2^t) := Nat.dvd_of_mod_eq_zero (by
    rw [squaring_eq, Nat.mod_add_mod] at hres
    simpa only [Nat.add_comm] using hres)
  apply hh.trans
  rw [he,pow_mul]
  simpa [Nat.add_comm] using Odd.nat_add_dvd_pow_add_pow (257^(2^t)) 1 (show Odd (2*m+1) from ⟨m,rfl⟩)

end OMA.Fermat257
#print axioms OMA.Fermat257.system_of_unitary
