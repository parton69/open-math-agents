import TerminalOrders

/-! An exponent-independent finite obstruction for pure terminals at the repeated seed. -/
namespace OMA.UnitaryForest

theorem pure_dyadic {q e t v j : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (he : e=2^(8+t)*v) (hqseed : q∣257^e+1) (hpure : q+1=2*257^j) :
    2^t∣j := by
  by_cases ht : t=0
  · simp [ht]
  have hj : j≠0 := by rintro rfl; norm_num at hpure; have := hq.two_le; omega
  have hgt : 1<257^j := Nat.one_lt_pow hj (by decide)
  have hs := dyadic_seed (t:=8+t) hq hq2 (he ▸ dvd_mul_right _ _) hqseed
  have heq : q-1=2*(257^j-1) := by omega
  rw [heq,pow_succ,mul_comm (2^(8+t)) 2] at hs
  have hval := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hs
  have h9 : 512∣257^j-1 := (show 2^9∣2^(8+t) from pow_dvd_pow 2 (by omega)).trans hval
  have je : Even j := by
    by_contra h
    obtain ⟨l,hl⟩ := Nat.not_even_iff_odd.mp h
    have hm : 257^j%512=257 := by
      rw [hl,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (257^2) l 512,
        show (257:ℕ)^2%512=1 by decide,one_pow]
      norm_num
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 257^j-1≠0)).mp hval
  have hLTE := padicValNat.pow_two_sub_one (by decide : 1<257) (by decide : ¬2∣257) hj je
  have a : 1≤padicValNat 2 (257+1) := (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  have b : ¬2≤padicValNat 2 (257+1) := fun h => (by decide : ¬2^2∣257+1)
    ((padicValNat_dvd_iff_le (by decide)).mpr h)
  have c : 8≤padicValNat 2 (257-1) := (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  have f : ¬9≤padicValNat 2 (257-1) := fun h => (by decide : ¬2^9∣257-1)
    ((padicValNat_dvd_iff_le (by decide)).mpr h)
  exact (padicValNat_dvd_iff_le hj).mpr (by omega)

theorem pure_fermat_divisor {q j e t v : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (he : e=2^(8+t)*v) (hd : q∣257^e+1) (hj : q+1=2*257^j) :
    q∣2^(256*v)-1 ∨ q∣2^(256*v)+1 := by
  obtain ⟨k,hk⟩ := pure_dyadic hq hq2 he hd hj
  have hm : e=2^t*(256*v) := by rw [he,pow_add];norm_num;ring
  have z (l : ℕ) : (257:ZMod q)^(2^t*l)=((257:ZMod q)^(2^t))^l := pow_mul ..
  let b : ZMod q := 257^(2^t)
  have hseed : b^(256*v)= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    rw [hm,z] at h
    change ((257:ZMod q)^(2^t))^(256*v)= -1
    linear_combination h
  have hpure : (2:ZMod q)*b^k=1 := by
    have h := congrArg (Nat.cast : ℕ→ZMod q) hj
    push_cast at h
    simp only [ZMod.natCast_self,zero_add] at h
    rw [hk,z] at h
    exact h.symm
  have hpow := congrArg (fun x:ZMod q => x^(256*v)) hpure
  simp only [mul_pow,one_pow,←pow_mul] at hpow
  rw [Nat.mul_comm k (256*v),pow_mul b (256*v) k,hseed] at hpow
  rcases Nat.even_or_odd k with heven | hodd
  · left
    rw [heven.neg_one_pow,mul_one] at hpow
    have hpos : 1≤2^(256*v) := Nat.one_le_pow _ _ (by decide)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub hpos]
    linear_combination hpow
  · right
    rw [hodd.neg_one_pow,mul_neg, mul_one] at hpow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hpow

theorem pure_cut {q j e t v : ℕ} (hq : q.Prime) (hq2 : q≠2) (hv : 0<v)
    (he : e=2^(8+t)*v) (hd : q∣257^e+1) (hj : q+1=2*257^j) :
    j<32*v := by
  have mpos : 1<2^(256*v) := Nat.one_lt_pow (by omega) (by decide)
  have hle : q≤2^(256*v)+1 := by
    rcases pure_fermat_divisor hq hq2 he hd hj with h | h
    · have := Nat.le_of_dvd (by omega : 0<2^(256*v)-1) h
      omega
    · exact Nat.le_of_dvd (by positivity) h
  by_contra! hn
  have jpos : j≠0 := by omega
  have hlt : 2^(256*v)<257^j := by
    have e : 256*v=8*(32*v) := by omega
    rw [e,pow_mul,show (2:ℕ)^8=256 by decide]
    exact (Nat.pow_le_pow_right (by decide) hn).trans_lt (Nat.pow_lt_pow_left (by decide) jpos)
  omega

set_option maxRecDepth 4096 in
theorem no_pure_power_terminal {q j e t : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (he : e=2^(8+t)) (hd : q∣257^e+1) : q+1≠2*257^j := by
  intro hj
  have hf := pure_fermat_divisor (v:=1) hq hq2 (by simpa using he) hd hj
  have hc := pure_cut (v:=1) hq hq2 (by decide) (by simpa using he) hd hj
  have jpos : j≠0 := by rintro rfl; norm_num at hj; have := hq.two_le; omega
  have hn : ∀ l ∈ List.range 32, l≠0 → ¬((2*257^l-1)∣2^256-1 ∨ (2*257^l-1)∣2^256+1) := by decide
  have eq : q=2*257^j-1 := by omega
  exact hn j (List.mem_range.mpr (by omega)) jpos (by simpa [eq] using hf)

#print axioms pure_cut
#print axioms no_pure_power_terminal
end OMA.UnitaryForest
