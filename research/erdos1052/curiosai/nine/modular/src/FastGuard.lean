import Split

/-! A prime-power component can be tested with one integer logarithm. -/
namespace OMA.ComponentSearch

def powTest (n : ℕ) : Bool :=
  decide (1 < n) && n.minFac ^ Nat.log n.minFac n == n

theorem powTest_iff (n : ℕ) : powTest n = true ↔ IsPrimePow n := by
  simp only [powTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨hn,he⟩
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    apply (isPrimePow_nat_iff _).mpr
    refine ⟨_,_,hp,?_, he⟩
    by_contra! hz
    rw [Nat.le_zero.mp hz,pow_zero] at he
    omega
  · intro hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [hp.pow_minFac hk.ne',Nat.log_pow hp.one_lt]
    exact ⟨hn.one_lt,rfl⟩

def fastUsable (minTwo lo : ℕ) (used : List ℕ) (x : ℕ) : Bool :=
  decide (lo ≤ x) && x.Coprime used.prod && powTest x && decide (x.minFac = 2 → minTwo ≤ x)

theorem fastUsable_eq {minTwo lo x : ℕ} {used : List ℕ} (hu : ∀ p ∈ used, p.Prime) :
    fastUsable minTwo lo used x = usable minTwo lo used x := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastUsable,usable,Bool.and_eq_true,decide_eq_true_eq,powTest_iff]
  constructor
  · rintro ⟨⟨⟨hl,hcop⟩,hp⟩,hh⟩
    refine ⟨hl,hp,?_,hh⟩
    intro hm
    have h1 := Nat.eq_one_of_dvd_coprimes hcop (Nat.minFac_dvd x)
      (List.dvd_prod hm)
    exact (Nat.minFac_prime (ne_of_gt hp.one_lt)).ne_one h1
  · rintro ⟨hl,hp,hused,hh⟩
    refine ⟨⟨⟨hl,?_⟩,hp⟩,hh⟩
    obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
    rw [hpr.pow_minFac hk.ne'] at hused
    apply Nat.Coprime.pow_left _
    apply Nat.coprime_list_prod_right_iff.mpr
    intro q hq
    apply (Nat.Prime.coprime_iff_not_dvd hpr).mpr
    intro hd
    exact hused ((Nat.prime_dvd_prime_iff_eq hpr (hu q hq)).mp hd ▸ hq)

end OMA.ComponentSearch
