import EvenCore

/-! Powers of an odd prime consume at most the two-adic capacity of the prime's successor. -/
namespace OMA.ComponentSearch

theorem odd_power_successor_capacity {p : ℕ} (ho : Odd p) (e : ℕ) :
    padicValNat 2 (p^e+1) ≤ padicValNat 2 (p+1) := by
  let t := padicValNat 2 (p+1)
  have h0 : 1 ≤ t := (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp (by
    rw [pow_one]; obtain ⟨v,hv⟩ := ho; omega)
  have hd : 2^(t+1) ∣ 2*(p+1) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 pow_padicValNat_dvd
  have hs : p^2 ≡ 1 [MOD 2*(p+1)] := by
    obtain ⟨v,hv⟩ := ho
    exact (Nat.modEq_iff_dvd.mpr ⟨(v:ℤ),by push_cast; rw [hv]; push_cast; ring⟩).symm
  have alternatives : p^e ≡ 1 [MOD 2*(p+1)] ∨ p^e ≡ p [MOD 2*(p+1)] := by
    rcases Nat.even_or_odd e with ⟨u,rfl⟩|⟨u,rfl⟩
    · left
      simpa [← two_mul,pow_mul] using hs.pow u
    · right
      simpa [pow_succ,pow_mul,pow_two] using (hs.pow u).mul_right p
  by_contra! hgt
  have hq : 2^(t+1) ∣ p^e+1 :=
    (padicValNat_dvd_iff_le (show p^e+1≠0 by omega)).mpr (Nat.succ_le_of_lt hgt)
  rcases alternatives with he|he
  · have hsmall := ((he.add_right 1).dvd_iff hd).mp hq
    have hle := Nat.le_of_dvd (by decide : 0<1+1) hsmall
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+1 by omega)
    omega
  · have hsmall := ((he.add_right 1).dvd_iff hd).mp hq
    have hp : t+1 ≤ t := (padicValNat_dvd_iff_le (show p+1≠0 by omega)).mp hsmall
    omega

theorem primepower_successor_capacity {x : ℕ} (hx : IsPrimePow x) (ho : x.minFac ≠ 2) :
    padicValNat 2 (x+1) ≤ padicValNat 2 (x.minFac+1) := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hx
  rw [hp.pow_minFac he.ne'] at ho ⊢
  exact odd_power_successor_capacity (hp.odd_of_ne_two ho) e

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.odd_power_successor_capacity
