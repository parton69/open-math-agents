/-
A complementary residue family below the cubic-root scale.
Prepared for Maurizio Parton, 1 December 2026. Apache-2.0.
Primality remains an explicit hypothesis; no infinitude is asserted.
-/
import DyadicFamily

namespace WeirdAbundance.BelowCube

open WeirdAbundance WeirdAbundance.Construction

set_option maxHeartbeats 1000000

def offset (x c : ℤ) : ℤ := x^2+c*x+c^2-c^3+2
def first (x c : ℤ) : ℤ := DyadicFamily.core x+offset x c
def second (x c : ℤ) : ℤ := (x-c)*first x c+(x-c)+1
def excess (x c : ℤ) : ℤ :=
  DyadicFamily.core x*(first x c+1)-offset x c*second x c

theorem first_formula (x c : ℤ) :
    first x c = x^3+x^2+c*x+c^2-c^3+1 := by
  dsimp [first,DyadicFamily.core,offset]
  ring

theorem first_factorization (x c : ℤ) :
    first x c = (x-c+1)*(x^2+x*c+c^2)+1 := by
  rw [first_formula]
  ring

theorem bezout_identity (x c : ℤ) :
    (1+(x-c)*(x^2+x*c+c^2))*first x c-
      (x^2+x*c+c^2)*second x c = 1 := by
  dsimp [second]
  rw [first_factorization]
  ring

theorem core_identity (x c : ℤ) :
    DyadicFamily.core x = (x-c)*(offset x c+(c^3-2))+(c^3-2)+1 := by
  dsimp [DyadicFamily.core,offset]
  ring

private theorem cube_bound (c : ℤ) (hc : 2 ≤ c) : 8 ≤ c^3 := by
  have hc0 : 0 ≤ c := by omega
  have hc2 : 0 ≤ c-2 := by omega
  have h : 0 ≤ (c-2)*(c^2+2*c+4) := by positivity
  nlinarith only [h]

private theorem x_bound (x c : ℤ) (hc : 2 ≤ c)
    (hx : c^3+c-1 ≤ x) : 9 ≤ x := by
  have h := cube_bound c hc
  omega

theorem residue_gap (x c : ℤ) (hc : 2 ≤ c) (hx : c^3+c-1 ≤ x) :
    ((x-c)+1)*(c^3-2)+1 < offset x c := by
  have hx9 := x_bound x c hc hx
  have hx0 : 0 ≤ x := by omega
  have hc0 : 0 ≤ c := by omega
  have hc2 : 0 ≤ c-2 := by omega
  have hd : 0 ≤ x-c^3-c+1 := by omega
  have pos : 0 < x*(x-c^3-c+1)+(2*c+1)*x+
      (c-2)^4+6*(c-2)^3+13*(c-2)^2+10*(c-2)+3 := by positivity
  have identity : offset x c-((x-c)+1)*(c^3-2)-1 =
      x*(x-c^3-c+1)+(2*c+1)*x+
        (c-2)^4+6*(c-2)^3+13*(c-2)^2+10*(c-2)+3 := by
    dsimp [offset]
    ring
  omega

/-- A block-free family with t below x and with excess at least its larger factor. -/
theorem admissible (x c : ℤ) (hc : 2 ≤ c) (hx : c^3+c-1 ≤ x) :
    2 ≤ offset x c ∧ offset x c < DyadicFamily.core x ∧ first x c < second x c ∧
      second x c ≤ excess x c ∧
        BlockFree (DyadicFamily.core x) (first x c) (second x c) (excess x c) := by
  have hx9 := x_bound x c hc hx
  have hx0 : 0 ≤ x := by omega
  have hx2 : 0 ≤ x-2 := by omega
  have hM : 3 ≤ DyadicFamily.core x := by
    have h : 0 ≤ (x-2)*(x^2+2*x+4) := by positivity
    dsimp [DyadicFamily.core]
    nlinarith only [h]
  have hr : 1 ≤ c^3-2 := by have := cube_bound c hc; omega
  have hrt : c^3-2 < x-c := by omega
  exact positive_parameter_family (DyadicFamily.core x) (offset x c) (x-c) (c^3-2)
    hM hr hrt (core_identity x c) (residue_gap x c hc hx)

/-- A second dyadic construction, conditional only on the two explicit primes. -/
theorem primitive_weird_of_primes (m p q : ℕ) (c : ℤ) (hm : 4 ≤ m)
    (hc : 2 ≤ c) (hx : c^3+c-1 ≤ (2 : ℤ)^m)
    (hp : p.Prime) (hq : q.Prime)
    (hpd : (p : ℤ) = first ((2 : ℤ)^m) c)
    (hqd : (q : ℤ) = second ((2 : ℤ)^m) c) :
    (2^(3*m-1)*p*q).Weird ∧
      ∀ a ∈ (2^(3*m-1)*p*q).properDivisors, ¬ a.Weird := by
  let x : ℤ := 2^m
  have hbinary : (2 : ℤ)^(3*m-1+1)-1 = DyadicFamily.core x := by
    rw [show 3*m-1+1 = 3*m by omega]
    exact (DyadicFamily.core_power_two m).symm
  have hr : 1 ≤ c^3-2 := by have := cube_bound c hc; omega
  have hrt : c^3-2 < x-c := by dsimp [x]; omega
  apply primitive_weird_of_residue_parameters (3*m-1) p q
    (offset x c) (x-c) (c^3-2) (by omega) hp hq hr hrt
  · rw [hbinary]
    exact core_identity x c
  · exact residue_gap x c hc hx
  · rw [hbinary]
    exact hpd
  · rw [hpd]
    exact hqd

end WeirdAbundance.BelowCube
