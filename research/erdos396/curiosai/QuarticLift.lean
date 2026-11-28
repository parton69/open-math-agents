import QuarticFour

/-! An explicit quadratic pullback of the four-consecutive quartic whose
fourth shift factors entirely into polynomials of degree two. -/

namespace OMA.QuarticLift

open OMA.QuarticFour

def s (v : ℕ) := 51840*v+1061
def w (v : ℕ) := 3784320*v^2+154906*v+1585

theorem lift_identity (v : ℕ) : 180*t (w v)+7093=73*(s v)^2 := by
  dsimp [w,t,s]; ring

def f₁ (v : ℕ) := 8409600*v^2+344560*v+3529
def f₂ (v : ℕ) := 1961791488*v^2+80227584*v+820147
def f₃ (v : ℕ) := 3405888*v^2+140598*v+1451
def f₄ (v : ℕ) := 1816473600*v^2+73724160*v+748049

/-- Complete factorization of the fourth shift into four positive quadratics. -/
theorem fourth_factors (v : ℕ) :
    N (w v)-3=4*f₁ v*f₂ v*f₃ v*f₄ v := by
  dsimp [N,a,w,f₁,f₂,f₃,f₄]
  rw [Nat.add_sub_assoc (by decide : 3≤5)]
  ring

private lemma fourth_safe {v p : ℕ} (hp : p.Prime) (hc : 2*t (w v)<p) :
    ¬p∣N (w v)-3 := by
  have ht : 23≤t (w v) := by dsimp [t]; omega
  have ha : f₁ v < 2*t (w v) ∧ f₂ v < 2*t (w v) ∧
      f₃ v < 2*t (w v) ∧ f₄ v < 2*t (w v) := by
    dsimp [f₁,f₂,f₃,f₄,t,w]; constructor <;> [omega;constructor <;> [omega;constructor <;> omega]]
  obtain ⟨h1,h2,h3,h4⟩ := ha
  have mk (z : ℕ) (hz : 0<z) (hz' : z<2*t (w v)) : ¬p∣z :=
    Nat.not_dvd_of_pos_of_lt hz (hz'.trans hc)
  rw [fourth_factors]
  simp only [hp.dvd_mul]
  rcases (show ¬p∣4 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) with h
  exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨h,mk _ (by dsimp [f₁]; omega) h1⟩,
    mk _ (by dsimp [f₂]; omega) h2⟩,mk _ (by dsimp [f₃]; omega) h3⟩,
    mk _ (by dsimp [f₄]; omega) h4⟩

/-- Every prime past a linear cutoff in t supplies the whole four-term valuation. -/
theorem lifted_large_prime_safe {v p : ℕ} (hp : p.Prime) (hc : 2*t (w v)<p) :
    ((N (w v)).descFactorial 4).factorization p ≤ (N (w v)).centralBinom.factorization p := by
  have ht : 23≤t (w v) := by dsimp [t]; omega
  apply safe_of_high hp (by omega)
  intro i q hi he
  by_cases h3 : i<3
  · exact first_three hp hc h3 he
  · have hi3 : i=3 := by omega
    subst i
    exact (fourth_safe hp hc ⟨q,he⟩).elim

/-- The cutoff can be expressed solely in terms of the endpoint: any deficit
requires p ≤ 18 N^(1/4). -/
theorem lifted_safe_at_endpoint {v p : ℕ} (hp : p.Prime)
    (h : 18^4*N (w v)<p^4) :
    ((N (w v)).descFactorial 4).factorization p ≤ (N (w v)).centralBinom.factorization p := by
  apply lifted_large_prime_safe hp
  have ht := (parametrization (w v)).1
  have hn := (parametrization (w v)).2.1
  have hx0 : 35 ≤ x (w v) := by dsimp [x,a]; omega
  have hn0 : 1 ≤ N (w v) := by dsimp [N]; omega
  have h1 : (t (w v))^2 ≤ 16*x (w v) := by omega
  have h2 : (x (w v))^2 ≤ 25*N (w v) := by omega
  have cap : (2*t (w v))^4 ≤ 18^4*N (w v) := calc
    _ = 16*((t (w v))^2)^2 := by ring
    _ ≤ 16*(16*x (w v))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (16*16^2)*((x (w v))^2) := by ring
    _ ≤ (16*16^2)*(25*N (w v)) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := by ring_nf; omega
  by_contra! hbad
  have h4 := Nat.pow_le_pow_left hbad 4
  omega

end OMA.QuarticLift

#print axioms OMA.QuarticLift.fourth_factors
#print axioms OMA.QuarticLift.lifted_safe_at_endpoint
