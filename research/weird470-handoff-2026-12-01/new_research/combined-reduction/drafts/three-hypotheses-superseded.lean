import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3
import Mathlib

/-!
# Complementary dyadic prime-pair constructions with large excess

For x=2^m, two explicit polynomial families place the quotient parameter
above or below x. Each arithmetic child proves excess >= q and the full
residue obstruction without prime assumptions. The remaining child asks
for prime pairs in either admissible finite window, at arbitrarily large
scales. Local admissibility and irreducibility alone do not prove this.

Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro).
Development candidate: exact platform checking is recorded separately.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2

/-- The arithmetic obstruction for the family above the cubic-root scale.
Additive equations avoid truncated subtraction in the definition of p. -/
def H1 : Prop :=
  ∀ x c p q : ℕ, 3 ≤ c → c^3+3 ≤ x+c →
    p+(c+1)*x+c = x^3+x^2+c^3+c^2 → q = (x+c)*(p+1)+1 →
    let B := x^3
    let S := (B-1)*(p+1)*(q+1)
    B < p ∧ p < q ∧ B*p*q < S ∧ q ≤ S-B*p*q ∧
      (∀ a b : ℕ, a < B → b < B →
        ¬ (a*p+b*q ≤ S-B*p*q ∧ S-B*p*q < a*p+b*q+B))

/-- The corresponding obstruction below the cubic-root scale.
The window implies c <= x, so x-c is an exact natural difference. -/
def H2 : Prop :=
  ∀ x c p q : ℕ, 2 ≤ c → c^3+c ≤ x+1 →
    p+c^3 = x^3+x^2+c*x+c^2+1 → q = (x-c)*(p+1)+1 →
    let B := x^3
    let S := (B-1)*(p+1)*(q+1)
    B < p ∧ p < q ∧ B*p*q < S ∧ q ≤ S-B*p*q ∧
      (∀ a b : ℕ, a < B → b < B →
        ¬ (a*p+b*q ≤ S-B*p*q ∧ S-B*p*q < a*p+b*q+B))

/-- The open distribution problem: prime values in either moving finite
window at arbitrarily large dyadic scales. -/
def H3 : Prop :=
  ∀ J : ℕ, ∃ m c p q : ℕ, J ≤ m ∧ 4 ≤ m ∧ p.Prime ∧ q.Prime ∧
    ((3 ≤ c ∧ c^3+3 ≤ 2^m+c ∧
      p+(c+1)*2^m+c = (2^m)^3+(2^m)^2+c^3+c^2 ∧
      q = (2^m+c)*(p+1)+1) ∨
    (2 ≤ c ∧ c^3+c ≤ 2^m+1 ∧
      p+c^3 = (2^m)^3+(2^m)^2+c*2^m+c^2+1 ∧
      q = (2^m-c)*(p+1)+1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_parts_ii_R3.H2 := by
  intro above below hits K
  obtain ⟨m,c,p,q,hm,hfour,hp,hq,description⟩ := hits K
  have arithmetic :
      (2^m)^3 < p ∧ p < q ∧ (2^m)^3*p*q < ((2^m)^3-1)*(p+1)*(q+1) ∧
      q ≤ ((2^m)^3-1)*(p+1)*(q+1)-(2^m)^3*p*q ∧
      (∀ a b : ℕ, a < (2^m)^3 → b < (2^m)^3 →
        ¬ (a*p+b*q ≤ ((2^m)^3-1)*(p+1)*(q+1)-(2^m)^3*p*q ∧
          ((2^m)^3-1)*(p+1)*(q+1)-(2^m)^3*p*q < a*p+b*q+(2^m)^3)) := by
    rcases description with ⟨hc,window,pdef,qdef⟩ | ⟨hc,window,pdef,qdef⟩
    · exact above (2^m) c p q hc window pdef qdef
    · exact below (2^m) c p q hc window pdef qdef
  obtain ⟨lower,order,abundant,_,gap⟩ := arithmetic
  have scale : 2^(3*m-1+1) = (2^m)^3 := by
    rw [show 3*m-1+1 = m*3 by omega, pow_mul]
  refine ⟨3*m-1,p,q,by omega,hp,hq,?_,?_,order.ne,?_,?_⟩
  · simpa only [scale] using lower
  · simpa only [scale] using lower.trans order
  · simpa only [scale] using abundant
  · intro a b ha hb
    rw [scale] at ha hb ⊢
    exact gap a b ha hb

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
