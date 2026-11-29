import Mathlib

/-! A residual equation for an increasing list of distinct prime-power components. -/
namespace OMA.ComponentSearch

/-- P/Q is the abundancy required of the remaining components. -/
structure Tail (k lo P Q : ℕ) (used xs : List ℕ) : Prop where
  ordered : xs.Pairwise (· < ·)
  length_eq : xs.length = k
  floor : ∀ x ∈ xs, lo ≤ x
  powers : ∀ x ∈ xs, IsPrimePow x
  distinct : (used ++ xs.map Nat.minFac).Nodup
  two : 2 ∈ used ++ xs.map Nat.minFac
  balance : Q * (xs.map (·+1)).prod = P * xs.prod

theorem tail_step {k lo P Q x : ℕ} {used xs : List ℕ}
    (h : Tail (k+1) lo P Q used (x::xs)) {P' Q' g : ℕ}
    (hg : 0 < g) (hp : P*x = P'*g) (hq : Q*(x+1) = Q'*g) :
    Tail k (x+1) P' Q' (used ++ [x.minFac]) xs := by
  have ho := List.pairwise_cons.mp h.ordered
  refine ⟨ho.2, by simpa using h.length_eq, fun y hy => ho.1 y hy,
    fun y hy => h.powers y (List.mem_cons_of_mem _ hy), ?_, ?_, ?_⟩
  · simpa using h.distinct
  · simpa using h.two
  · have hb := h.balance
    simp only [List.map_cons,List.prod_cons,← Nat.mul_assoc,hp,hq] at hb
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa only [Nat.mul_left_comm, Nat.mul_assoc,
      Nat.mul_comm] using hb)

theorem upperRatio (xs : List ℕ) (m : ℕ) (h : ∀ x ∈ xs, m ≤ x) :
    (xs.map (·+1)).prod * m ^ xs.length ≤ xs.prod * (m+1)^xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have h1 : (y+1)*m ≤ y*(m+1) := by nlinarith [h y (by simp)]
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
    simpa only [List.map_cons, List.prod_cons, List.length_cons, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul h1 h2

theorem cutoff {k lo P Q x U : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs))
    (hcut : Q * (U+1)^k < P * U^k) : x < U := by
  by_contra! hh
  have hx : ∀ y ∈ x::xs, U ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ht
    · exact hh
    · exact hh.trans (List.pairwise_cons.mp h.ordered |>.1 y ht).le
  have hbound := Nat.mul_le_mul_left Q (upperRatio (x::xs) U hx)
  rw [h.length_eq, ← Nat.mul_assoc, h.balance] at hbound
  have hpos : 0 < (x::xs).prod := List.prod_pos fun y hy => (h.powers y hy).one_lt.trans_le' (by decide)
  have := Nat.mul_lt_mul_of_pos_right hcut hpos
  simp only [mul_assoc, mul_left_comm, mul_comm] at hbound this
  omega

end OMA.ComponentSearch

namespace OMA.ComponentSearch

theorem strict_gain (x : ℕ) (xs : List ℕ) : (x::xs).prod < ((x::xs).map (·+1)).prod := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    change x*(y::ys).prod < (x+1)*((y::ys).map (·+1)).prod
    have h := ih y
    nlinarith only [Nat.mul_le_mul_left x h.le, h, Nat.zero_le (y::ys).prod]

theorem below_target {k lo P Q x : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hq : 0 < Q) : Q < P := by
  have hh := Nat.mul_lt_mul_of_pos_left (strict_gain x xs) hq
  rw [h.balance] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem next_primepow {k lo P Q x : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) : IsPrimePow x ∧ lo ≤ x ∧ x.minFac ∉ used := by
  refine ⟨h.powers x List.mem_cons_self,h.floor x List.mem_cons_self,?_⟩
  have hd := List.pairwise_append.mp h.distinct
  exact fun hin => hd.2.2 _ hin _ List.mem_cons_self rfl

/-- A computable conservative endpoint; a verified multiplication detects any unfinished bound. -/
def upper (k P Q : ℕ) := k*P/(P-Q)+1

end OMA.ComponentSearch
