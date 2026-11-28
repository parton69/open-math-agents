import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace OMA.CentralWindowBridge

/-- The factorial-square event at `m` amounts to the entire doubled window
at the shifted endpoint `m+k` dividing the middle binomial coefficient. -/
theorem doubled_window_iff (m k : ℕ) :
    (m+k).factorial^2 ∣ (2*m).factorial ↔
    (2*(m+k)).descFactorial (2*k) ∣ (m+k).centralBinom := by
  let N := m+k
  let D := (2*N).descFactorial (2*k)
  have hD : (2*m).factorial*D=(2*N).factorial := by
    have := Nat.factorial_mul_descFactorial (n:=2*N) (k:=2*k) (by dsimp [N];omega)
    simpa only [show 2*N-2*k=2*m by dsimp [N];omega] using this
  have hC : N.centralBinom*N.factorial^2 = (2*N).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,pow_two,← Nat.mul_assoc]
    simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial N N
  have hDp : 0<D := Nat.descFactorial_pos.mpr (by dsimp [N]; omega)
  obtain h | h := Nat.eq_zero_or_pos N.factorial
  · exact (Nat.factorial_ne_zero _ h).elim
  have hA : 0<N.factorial^2 := pow_pos h _
  change N.factorial^2 ∣ (2*m).factorial ↔ D ∣ N.centralBinom
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,Nat.eq_of_mul_eq_mul_right hA ?_⟩
    calc N.centralBinom*N.factorial^2 = (2*N).factorial := hC
      _ = (2*m).factorial*D := hD.symm
      _ = D*j*N.factorial^2 := by rw [hj]; ring
  · rintro ⟨j,hj⟩
    refine ⟨j,Nat.eq_of_mul_eq_mul_right hDp ?_⟩
    calc (2*m).factorial*D = (2*N).factorial := hD
      _ = N.centralBinom*N.factorial^2 := hC.symm
      _ = N.factorial^2*j*D := by rw [hj]; ring

/-- The even entries of the doubled interval supply `2^k` times the whole
terminal window. The statement also treats empty windows. -/
theorem evens_dvd_doubled (m k : ℕ) :
    2^k*(m+k).descFactorial k ∣ (2*(m+k)).descFactorial (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨(2*(m+k)+1)*j,?_⟩
    rw [show 2*(m+(k+1))=2*(m+k)+1+1 by omega,
      show 2*(k+1)=2*k+1+1 by omega,Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ,hj,
      show m+(k+1)=(m+k)+1 by omega,Nat.succ_descFactorial_succ,pow_succ]
    ring

/-- Exact, witness-by-witness transfer from the factorial-square problem to
Erdős 396, including a spare factor `2^k`. -/
theorem factorial_square_to_window {m k : ℕ} (h : (m+k).factorial^2 ∣ (2*m).factorial) :
    2^k*(m+k).descFactorial k ∣ (m+k).centralBinom :=
  (evens_dvd_doubled m k).trans ((doubled_window_iff m k).mp h)

end OMA.CentralWindowBridge

#print axioms OMA.CentralWindowBridge.doubled_window_iff
#print axioms OMA.CentralWindowBridge.factorial_square_to_window
