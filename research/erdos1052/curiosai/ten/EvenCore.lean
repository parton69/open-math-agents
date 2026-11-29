import Verify
import ParityBudget
import FastGuard

/-! Necessary arithmetic tests once the even component is already assigned. -/
namespace OMA.ComponentSearch

def primeList (ps : List ℕ) := ∀ p ∈ ps, p.Prime

theorem denominator_coprime_old {k lo P Q : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P) (hpr : primeList used) :
    Q.Coprime used.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply (hpr p hp).coprime_iff_not_dvd.mpr
  intro hd
  have hQdiv : Q ∣ xs.prod := hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
  have hbx := base_of_dvd_prod (hpr p hp) h.powers (hd.trans hQdiv)
  exact List.disjoint_of_nodup_append h.distinct hp (List.mem_toFinset.mp hbx)

def earlyEven (k P Q usedProd : ℕ) : Bool :=
  decide (P ≤ Q) || !(Q.Coprime usedProd) || decide (P % (2^k) ≠ 0)

theorem earlyEven_false {k lo P Q x : ℕ} {used ys : List ℕ}
    (h : Tail k lo P Q used (x::ys)) (hc : Q.Coprime P) (hQ : 0<Q)
    (hpr : primeList used) (h2 : 2 ∈ used) : earlyEven k P Q used.prod = false := by
  have ha := below_target h hQ
  have hb := denominator_coprime_old h hc hpr
  have hd := Nat.mod_eq_zero_of_dvd (two_already_used h h2)
  simpa [earlyEven,not_le.mpr ha,hd] using hb

def forcedHints (Q : ℕ) (hints : List ℕ) := (hints.filter (fun p => Q%p==0)).dedup

theorem forcedHints_subset {k lo P Q : ℕ} {used xs hints : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P) (hpr : primeList hints) :
    (forcedHints Q hints).toFinset ⊆ bases xs := by
  intro p hp
  obtain ⟨hm,hd⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hp))
  have hQ : Q ∣ xs.prod := hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
  exact base_of_dvd_prod (hpr p hm) h.powers ((Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)).trans hQ)

def twoKnown (P Q : ℕ) (hints : List ℕ) : Option (List ℕ) :=
  if Q=1 then some [2]
  else
    let p := hints.foldl max 0
    if Q%p == 0 && 1 < p then
      some ((List.range (Nat.log p (Q*(3*Q)) +1)).filterMap fun e => fromEndpoint P Q (p^e))
    else none

private theorem foldMax_mem {l : List ℕ} (hn : l ≠ []) :
    l.foldl max 0 ∈ l := by
  have her (a : ℕ) (xs : List ℕ) : xs.foldl max a = a ∨ xs.foldl max a ∈ xs := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rcases ih (max a x) with h | h
      · by_cases hs : a ≤ x
        · right; rw [List.foldl_cons,h,max_eq_right hs]; simp
        · left; simpa [List.foldl,max_eq_left (Nat.le_of_not_ge hs)] using h
      · right; exact List.mem_cons_of_mem x h
  cases l with
  | nil => contradiction
  | cons x xs =>
    rw [List.foldl_cons, Nat.zero_max]
    exact List.mem_cons.mpr (her x xs)

theorem twoKnown_complete {P Q x y : ℕ} {hints opts : List ℕ}
    (hq : 0<Q) (hp : Q<P) (hc : P.Coprime Q) (hx : IsPrimePow x) (hy : IsPrimePow y)
    (hxy : x<y) (h : Q*(x+1)*(y+1)=P*x*y) (hpr : primeList hints)
    (hout : twoKnown P Q hints = some opts) : x ∈ opts := by
  apply lastTwo_complete (hint := hints.foldl max 0) hq hp hc hx hy hxy h
  unfold twoKnown at hout
  unfold lastTwo
  split <;> rename_i hQ
  · simp [hQ] at hout
    rw [←hout]
  simp only [if_neg hQ] at hout
  split at hout <;> rename_i htest
  · have hne : hints ≠ [] := by
      intro hh; simp [hh] at htest
    have hprime := hpr _ (foldMax_mem hne)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at htest
    rw [if_pos (by simp [htest.1,hprime])]
    exact hout
  · contradiction

end OMA.ComponentSearch
