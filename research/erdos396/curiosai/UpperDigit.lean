import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! A second digit of a linear-factor cofactor can force divisibility at an endpoint
of a product window. Used in the medium-to-large prime range for Erdős 396. -/
namespace OMA.WindowDigit

/-- A base-p digit at any position which is at least p/2 forces p to divide
the middle binomial. The remainder below that position can be arbitrary. -/
theorem carry_of_digit {p j h a : ℕ} (hp : p.Prime) (ha : a < p^j)
    (high : p ≤ 2 * (h % p)) : p ∣ (p^j*h+a).centralBinom := by
  let n := p^j*h+a
  let B := max (j+2) (Nat.log p (n+n)+1)
  have hq := Nat.mod_lt h hp.pos
  have hu := Nat.mul_le_mul_left (p^j) (Nat.succ_le_of_lt hq)
  have hR : p^j * (h%p) + a < p^(j+1) := by
    rw [pow_succ]
    nlinarith only [ha,hu]
  have hN : n = p^(j+1)*(h/p) + (p^j*(h%p)+a) := by
    have eq := congrArg (p^j * ·) (Nat.mod_add_div h p)
    dsimp [n]
    rw [pow_succ]
    nlinarith only [eq]
  have hmod : n % p^(j+1) = p^j*(h%p)+a := by
    rw [hN, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hR]
  have he : j+1 ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩
  have hcarry : p^(j+1) ≤ n % p^(j+1) + n % p^(j+1) := by
    rw [pow_succ] at *
    rw [hmod]
    have hu := Nat.mul_le_mul_left (p^j) high
    nlinarith only [hu,Nat.zero_le a]
  have hcard : 0 < ((Finset.Ico 1 B).filter
      (fun k => p^k ≤ n%p^k + n%p^k)).card :=
    Finset.card_pos.mpr ⟨j+1, Finset.mem_filter.mpr ⟨he,hcarry⟩⟩
  have hv : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (b := B) (by dsimp [B]; omega)]
    exact hcard
  simpa [n] using (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).2 hv

/-- For 0<k=c² mod M, a signed linear correction of size below p leaves
the quotient of q by p equal to the quotient of c² by M. -/
theorem quotient_of_split {p c q u v M : ℕ} (hM : 0 < M) (hp : 0 < p)
    (h : M*q+2*v*c = p*c^2+2*u*c)
    (small : 2*(u+v)*c < p) (hk : 0 < c^2%M) :
    q/p = c^2/M := by
  let b := c^2/M
  let k := c^2%M
  have hrem : k + M*b = c^2 := Nat.mod_add_div _ _
  have hquot := congrArg (p*·) hrem
  have hle : 1 ≤ k := hk
  have hlt : k+1 ≤ M := Nat.mod_lt _ hM
  have lo : M*(b*p) ≤ M*q := by
    have hlen := Nat.mul_le_mul_left p hle
    nlinarith only [small,h,hquot,hlen]
  have hi : M*q < M*((b+1)*p) := by
    have hlen := Nat.mul_le_mul_left p hlt
    nlinarith only [small,h,hquot,hlen]
  apply Nat.le_antisymm
  · have hhi := Nat.lt_of_mul_lt_mul_left hi
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr hhi)
  · exact (Nat.le_div_iff_mul_le hp).2 (Nat.le_of_mul_le_mul_left lo hM)

/-- A high digit of the small quadratic expression floor(c²/M), at a root of
M F=(x-s)(x+s), certifies the prime condition for the shifted endpoint. -/
theorem next_digit_carry {p c q u v M i : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hi : i < p) (h : M*q+2*v*c = p*c^2+2*u*c)
    (small : 2*(u+v)*c < p) (hk : 0 < c^2%M)
    (high : p ≤ 2*((c^2/M)%p)) : p ∣ (p*q+i).centralBinom := by
  have hd := quotient_of_split hM hp.pos h small hk
  rw [←hd] at high
  have hq := Nat.mod_lt q hp.pos
  have hu := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
  have hr : p*(q%p)+i < p^2 := by nlinarith only [hi,hu]
  have hN : p*q+i=p^2*(q/p)+(p*(q%p)+i) := by
    have he := congrArg (p*·) (Nat.mod_add_div q p)
    nlinarith only [he]
  rw [hN]
  exact carry_of_digit hp hr high

end OMA.WindowDigit
#print axioms OMA.WindowDigit.next_digit_carry
