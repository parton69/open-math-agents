module

public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace Weird470Optimization

/-- A transparent square-root bounded primality test for kernel certificates. -/
def primeSqrt (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ m ≤ Nat.sqrt n, 2 ≤ m → ¬ m ∣ n)

theorem primeSqrt_iff (n : ℕ) : primeSqrt n = true ↔ n.Prime := by
  rw [primeSqrt, decide_eq_true_eq, Nat.prime_def_le_sqrt]
  constructor
  · intro h
    exact ⟨h.1, fun m lo hi => h.2 m hi lo⟩
  · intro h
    exact ⟨h.1, fun m hi lo => h.2 m lo hi⟩

theorem primeSqrt_eq (n : ℕ) : primeSqrt n = decide n.Prime := by
  cases h : primeSqrt n <;> cases hp : decide n.Prime <;> try rfl
  · have p : n.Prime := of_decide_eq_true hp
    have := (primeSqrt_iff n).mpr p
    simp [h] at this
  · have p : n.Prime := (primeSqrt_iff n).mp h
    have ht : decide n.Prime = true := decide_eq_true p
    simp [hp] at ht

end Weird470Optimization

#print axioms Weird470Optimization.primeSqrt_eq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example : Weird470Optimization.primeSqrt 1093 = true := by decide +kernel

