import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3
import Mathlib

/-!
# High-excess dyadic polynomial prime pairs

For x=2^m and 3<=c with c^3-c+3<=x, put
  P=x^3+x^2-(c+1)*x+c^3+c^2-c,
  Q=(x+c)*(P+1)+1.
The arithmetic hypothesis separates a residue-gap theorem from the remaining
prime-value question. Its conclusion includes excess >= Q. In particular these
pairs lie outside the small-excess regime of Pajunen's sufficient Theorem 2.

The prime-value hypothesis remains open. Irreducibility and local admissibility
of P and Q, considered as polynomials in c with x fixed, do not imply prime
values in the moving finite range required here.

Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro).
Development candidate: the exact platform check has not yet been run.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2

/-- A purely arithmetic residue-gap statement, with no primality assumption.
The additive equation specifying p avoids truncated natural subtraction. -/
def H1 : Prop :=
  ∀ x c p q : ℕ, 3 ≤ c → c^3+3 ≤ x+c →
    p+(c+1)*x+c = x^3+x^2+c^3+c^2 → q = (x+c)*(p+1)+1 →
    let B := x^3
    let S := (B-1)*(p+1)*(q+1)
    B < p ∧ p < q ∧ B*p*q < S ∧ q ≤ S-B*p*q ∧
      (∀ a b : ℕ, a < B → b < B →
        ¬ (a*p+b*q ≤ S-B*p*q ∧ S-B*p*q < a*p+b*q+B))

/-- The open problem: simultaneous prime values in the admissible finite
c-window, at arbitrarily large dyadic scales. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ m c p q : ℕ, J ≤ m ∧ 5 ≤ m ∧ 3 ≤ c ∧
    c^3+3 ≤ 2^m+c ∧
    p+(c+1)*2^m+c = (2^m)^3+(2^m)^2+c^3+c^2 ∧
    q = (2^m+c)*(p+1)+1 ∧ p.Prime ∧ q.Prime

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3.H2 := by
  intro arithmetic hits K
  obtain ⟨m,c,p,q,hm,hfive,hc,hwindow,hpdef,hqdef,hp,hq⟩ := hits K
  obtain ⟨lower,order,abundant,_,gap⟩ :=
    arithmetic (2^m) c p q hc hwindow hpdef hqdef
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
