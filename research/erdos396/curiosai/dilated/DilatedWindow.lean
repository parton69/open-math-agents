import Mathlib

/-! Two-sided primewise transfer for finite patterns in Erdős 396. -/

namespace OMA.DilatedWindow

open Finset

private theorem next_val (n p : ℕ) :
    (n+1).factorization p + (n+1).centralBinom.factorization p =
    (2:ℕ).factorization p + (2*n+1).factorization p + n.centralBinom.factorization p := by
  have eq := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ n)
  simpa only [Nat.factorization_mul (by positivity : n+1≠0) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by positivity : 2*(2*n+1)≠0) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) (by positivity : 2*n+1≠0),
    Finsupp.add_apply] using eq

private theorem nd_add {p a b : ℕ} (h : p ∣ a) (hb : 0 < b) (hlt : b < p) : ¬p ∣ a+b := by
  intro hh
  exact (Nat.not_dvd_of_pos_of_lt hb hlt) ((Nat.dvd_add_iff_right h).mpr hh)

private theorem nd_subgap {p a b : ℕ} (h : p ∣ b) (hl : a < b) (hh : b-a < p) : ¬p ∣ a := by
  intro bad
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < b-a) hh) (Nat.dvd_sub h bad)

/-- Moving to a larger endpoint leaves the valuation unchanged whenever
the divisor is a multiple of p and the traversed interval has length < p/2. -/
theorem forward {m h p : ℕ} (hm : p ∣ m) (cut : 2*h < p) :
    (m+h).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h2 := Nat.factorization_eq_zero_of_lt (by omega : 2 < p)
    have a := Nat.factorization_eq_zero_of_not_dvd (nd_add hm (by omega : 0<h+1) (by omega))
    have dbl : p ∣ 2*m := dvd_mul_of_dvd_right hm 2
    have b := Nat.factorization_eq_zero_of_not_dvd (nd_add dbl (by omega : 0<2*h+1) (by omega))
    have e := next_val (m+h) p
    rw [show m+h+1=m+(h+1) by omega, show 2*(m+h)+1=2*m+(2*h+1) by omega,
      a,b,h2] at e
    simpa using e.trans (by simpa using ih (by omega))

/-- Moving to a strictly smaller endpoint gains the entire p-valuation of
the factor when p exceeds twice the distance. -/
theorem backward {n h p : ℕ} (hd : p ∣ n+h) (pos : 0<h) (cut : 2*h < p) :
    n.centralBinom.factorization p =
    (n+h).centralBinom.factorization p + (n+h).factorization p := by
  induction h generalizing n with
  | zero => omega
  | succ h ih =>
    have h2 := Nat.factorization_eq_zero_of_lt (by omega : 2<p)
    have dbl : p ∣ 2*(n+(h+1)) := dvd_mul_of_dvd_right hd 2
    have b := Nat.factorization_eq_zero_of_not_dvd
      (nd_subgap (a:=2*n+1) dbl (by omega) (by omega))
    have e := next_val n p
    rw [h2,b] at e
    by_cases hz : h=0
    · subst h
      simp only [zero_add] at e ⊢
      omega
    · have a := Nat.factorization_eq_zero_of_not_dvd
        (nd_subgap (a:=n+1) hd (by omega) (by omega))
      rw [a] at e
      have t := ih (n:=n+1) (by convert hd using 1; omega) (by omega) (by omega)
      rw [show n+1+h=n+(h+1) by omega] at t
      omega

/-- All centers in the same finite interval have an exact signed transfer. -/
theorem nearby {a j r D p : ℕ} (hj : j≤D) (hr : r≤D)
    (cut : 2*D < p) (hd : p ∣ a+j) :
    (a+r).centralBinom.factorization p = (a+j).centralBinom.factorization p +
      if r<j then (a+j).factorization p else 0 := by
  by_cases h : r<j
  · rw [if_pos h]
    have e : a+r+(j-r)=a+j := by omega
    simpa only [e] using backward (n:=a+r) (h:=j-r) (by rwa [e]) (by omega) (by omega)
  · rw [if_neg h,add_zero]
    have e : a+j+(r-j)=a+r := by omega
    simpa only [e] using forward (m:=a+j) (h:=r-j) hd (by omega)

/-- At each large prime, the whole mixed-power product at any center is
equivalent to the intrinsic prime tests at the individual offsets. -/
theorem product_primewise_iff {a r D p : ℕ} (S : Finset ℕ) (b : ℕ → ℕ)
    (ha : 0<a) (hr : r≤D) (hs : ∀ j ∈ S, j≤D) (cut : 2*D<p) :
    (∏ j ∈ S, (a+j)^(b j + if r<j then 1 else 0)).factorization p ≤
        (a+r).centralBinom.factorization p ↔
      ∀ j ∈ S, b j * (a+j).factorization p ≤ (a+j).centralBinom.factorization p := by
  classical
  have pos (i : ℕ) : a+i ≠ 0 := by omega
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (pos j))]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases some : ∃ j ∈ S, p ∣ a+j
  · obtain ⟨j,hj,hd⟩ := some
    have vanish (k : ℕ) (hk : k ∈ S) (hne : k≠j) : (a+k).factorization p=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hkdiv
      have hdj := hs j hj
      have hdk := hs k hk
      rcases lt_or_gt_of_ne hne with h|h
      · exact nd_subgap (a:=a+k) hd (by omega) (by omega) hkdiv
      · exact nd_subgap (a:=a+j) hkdiv (by omega) (by omega) hd
    rw [Finset.sum_eq_single_of_mem j hj (fun k hk hne => by rw [vanish k hk hne,mul_zero]),
      nearby (hs j hj) hr cut hd]
    constructor
    · intro h k hk
      by_cases e : k=j
      · subst k; split_ifs at h <;> simpa [Nat.add_mul] using h
      · simp [vanish k hk e]
    · intro h
      have hh:=h j hj
      split_ifs <;> simp_all [Nat.add_mul]
  · push Not at some
    simp_all [Nat.factorization_eq_zero_of_not_dvd,Finset.sum_eq_zero]

/-- Intrinsic divisibility at the offsets and the exact finite tests at the
small primes imply the whole mixed-power divisibility at any chosen center. -/
theorem product_dvd_at_center {a r D : ℕ} (S : Finset ℕ) (b : ℕ → ℕ)
    (ha : 0<a) (hr : r≤D) (hs : ∀ j ∈ S, j≤D)
    (gov : ∀ j ∈ S, (a+j)^(b j) ∣ (a+j).centralBinom)
    (small : ∀ p : ℕ, p.Prime → p≤2*D →
      (∏ j ∈ S, (a+j)^(b j + if r<j then 1 else 0)).factorization p ≤
        (a+r).centralBinom.factorization p) :
    (∏ j ∈ S, (a+j)^(b j + if r<j then 1 else 0)) ∣ (a+r).centralBinom := by
  apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.mpr
    (fun j _ => pow_ne_zero _ (by omega : a+j≠0))) (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases cut : p≤2*D
  · exact small p hp cut
  · apply (product_primewise_iff S b ha hr hs (by omega : 2*D<p)).mpr
    intro j hj
    have h := (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (by omega : a+j≠0))
      (Nat.centralBinom_ne_zero _)).mpr (gov j hj) p hp
    simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using h

end OMA.DilatedWindow

#print axioms OMA.DilatedWindow.nearby
#print axioms OMA.DilatedWindow.product_primewise_iff

#print axioms OMA.DilatedWindow.product_dvd_at_center
