/-
Natural-number interface for the verified variable dyadic residue construction.
This is the exact arithmetic H2 used by the combined R3.H2.R2 reduction.
Development source: compilation status is recorded separately.
-/
import BelowCube

namespace WeirdAbundance.BelowCubeArithmetic

set_option maxHeartbeats 1000000

theorem arithmetic_nat (x c p q : ℕ) (hc : 2 ≤ c)
    (hwindow : c^3+c ≤ x+1)
    (hpdef : p+c^3 = x^3+x^2+c*x+c^2+1)
    (hqdef : q = (x-c)*(p+1)+1) :
    let B := x^3
    let S := (B-1)*(p+1)*(q+1)
    B < p ∧ p < q ∧ B*p*q < S ∧ q ≤ S-B*p*q ∧
      (∀ a b : ℕ, a < B → b < B →
        ¬ (a*p+b*q ≤ S-B*p*q ∧ S-B*p*q < a*p+b*q+B)) := by
  have hcZ : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hxZ : (c : ℤ)^3+c-1 ≤ x := by
    have hh : (c : ℤ)^3+c ≤ (x : ℤ)+1 := by exact_mod_cast hwindow
    linarith only [hh]
  have hcubepositive : 0 < c^3 := pow_pos (by omega) _
  have hcx : c ≤ x := by omega
  have subCast : ((x-c : ℕ) : ℤ) = (x : ℤ)-c := by
    have hh : ((x-c : ℕ) : ℤ)+(c : ℤ) = x := by
      exact_mod_cast Nat.sub_add_cancel hcx
    omega
  obtain ⟨hd,hdM,orderZ,excessZ,free⟩ :=
    BelowCube.admissible (x : ℤ) (c : ℤ) hcZ hxZ
  have hpZ : (p : ℤ) = BelowCube.first (x : ℤ) c := by
    have hh : (p : ℤ)+(c : ℤ)^3 =
        (x : ℤ)^3+(x : ℤ)^2+(c : ℤ)*x+(c : ℤ)^2+1 := by
      exact_mod_cast hpdef
    dsimp [BelowCube.first, DyadicFamily.core, BelowCube.offset]
    nlinarith only [hh]
  have hqZ : (q : ℤ) = BelowCube.second (x : ℤ) c := by
    have hh : (q : ℤ) = ((x-c : ℕ) : ℤ)*((p : ℤ)+1)+1 := by
      exact_mod_cast hqdef
    rw [subCast] at hh
    rw [BelowCube.second, ← hpZ]
    nlinarith only [hh]
  rw [← hpZ, ← hqZ] at orderZ free
  rw [← hqZ] at excessZ
  have hpowZ : (1 : ℤ) ≤ (x : ℤ)^3 := by
    dsimp [DyadicFamily.core] at hdM
    linarith only [hd,hdM]
  have hpow : 1 ≤ x^3 := by exact_mod_cast hpowZ
  have hcoreCast : ((x^3-1 : ℕ) : ℤ) = (x : ℤ)^3-1 := by
    have hh : ((x^3-1 : ℕ) : ℤ)+1 = (x : ℤ)^3 := by
      exact_mod_cast Nat.sub_add_cancel hpow
    omega
  have lowerZ : (x : ℤ)^3 < p := by
    dsimp [BelowCube.first, DyadicFamily.core] at hpZ
    linarith only [hpZ,hd]
  have lower : x^3 < p := by exact_mod_cast lowerZ
  have order : p < q := by exact_mod_cast orderZ
  let S : ℕ := (x^3-1)*(p+1)*(q+1)
  let T : ℕ := x^3*p*q
  have identity : BelowCube.excess (x : ℤ) c = (S : ℤ)-(T : ℤ) := by
    have offsetZ : BelowCube.offset (x : ℤ) c =
        (p : ℤ)-((x : ℤ)^3-1) := by
      dsimp [BelowCube.first, DyadicFamily.core] at hpZ
      omega
    dsimp only [BelowCube.excess]
    rw [← hpZ, ← hqZ, offsetZ]
    dsimp only [S,T,DyadicFamily.core]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,hcoreCast]
    ring
  have qpositive : (0 : ℤ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have abundantZ : (T : ℤ) < S := by
    rw [identity] at excessZ
    linarith only [qpositive,excessZ]
  have abundant : T < S := by exact_mod_cast abundantZ
  have excessCast : ((S-T : ℕ) : ℤ) = BelowCube.excess (x : ℤ) c := by
    have hh : ((S-T : ℕ) : ℤ)+(T : ℤ) = (S : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel abundant.le
    linarith only [hh,identity]
  have excess : q ≤ S-T := by
    have hh : (q : ℤ) ≤ ((S-T : ℕ) : ℤ) := by
      rw [excessCast]
      exact excessZ
    exact_mod_cast hh
  change x^3 < p ∧ p < q ∧ T < S ∧ q ≤ S-T ∧ _
  refine ⟨lower,order,abundant,excess,?_⟩
  intro a b ha hb hbad
  let r : ℕ := (S-T)-(a*p+b*q)
  have hradd : r+(a*p+b*q) = S-T := Nat.sub_add_cancel hbad.1
  have hr : r < x^3 := by omega
  have haZ : (a : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (a : ℤ) < (x : ℤ)^3 := by exact_mod_cast ha
    dsimp [DyadicFamily.core]
    omega
  have hbZ : (b : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (b : ℤ) < (x : ℤ)^3 := by exact_mod_cast hb
    dsimp [DyadicFamily.core]
    omega
  have hrZ : (r : ℤ) ≤ DyadicFamily.core (x : ℤ) := by
    have hh : (r : ℤ) < (x : ℤ)^3 := by exact_mod_cast hr
    dsimp [DyadicFamily.core]
    omega
  apply free
  refine ⟨(r : ℤ),(a : ℤ),(b : ℤ),by positivity,hrZ,
    by positivity,haZ,by positivity,hbZ,?_⟩
  have hh : (r : ℤ)+((a : ℤ)*p+(b : ℤ)*q) = ((S-T : ℕ) : ℤ) := by
    exact_mod_cast hradd
  rw [excessCast] at hh
  linarith only [hh]

end WeirdAbundance.BelowCubeArithmetic
