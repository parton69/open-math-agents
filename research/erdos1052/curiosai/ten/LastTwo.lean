import Mathlib

/-! A prime divisor of a reduced missing denominator lies in one of the two
remaining prime powers. Both components have logarithmically many candidate
exponents. Recover the complementary component by one exact division. -/

namespace OMA.ComponentSearch

private theorem linear_other {P Q x y : ℕ} (hQ : 0 < Q)
    (h : Q * (x+1) * (y+1) = P*x*y) :
    0 < P*x - Q*(x+1) ∧
      (P*x - Q*(x+1)) * y = Q*(x+1) := by
  have hp : Q*(x+1) < P*x := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right y hle
    nlinarith only [hmul, h, Nat.mul_pos hQ (Nat.succ_pos x)]
  exact ⟨Nat.sub_pos_of_lt hp, by
    have e := congrArg (· * y) (Nat.sub_add_cancel hp.le)
    nlinarith only [e,h]⟩

theorem twoEndpointBounds {P Q x y : ℕ} (hQ : 0 < Q) (hP : Q < P)
    (hxy : x < y) (h : Q * (x+1) * (y+1) = P*x*y) :
    x < 3*Q ∧ y ≤ Q*(3*Q) := by
  obtain ⟨hd,hlin⟩ := linear_other hQ h
  have hle := Nat.mul_le_mul_left (P*x-Q*(x+1)) hxy.le
  have hs : (P*x-Q*(x+1)) + Q*(x+1) = P*x :=
    Nat.sub_add_cancel (by omega)
  have hx2 : x*x ≤ 2*Q*x+Q := by
    have hP1 := Nat.mul_le_mul_right (x*x) (Nat.succ_le_of_lt hP)
    nlinarith only [hle,hlin,congrArg (· * x) hs,hP1]
  have hx : x < 3*Q := by
    by_contra! hcmp
    have hm := Nat.mul_le_mul_right x hcmp
    have big : 2 ≤ x := by omega
    have hl := Nat.mul_le_mul_left Q big
    nlinarith only [hm,hx2,hl,hQ]
  have hy := Nat.mul_le_mul_right y (show 1 ≤ P*x-Q*(x+1) from hd)
  rw [one_mul,hlin] at hy
  exact ⟨hx,hy.trans (Nat.mul_le_mul_left _ hx)⟩

/-- Given either component, retain the smaller one if the recovered partner is integral. -/
def fromEndpoint (P Q z : ℕ) : Option ℕ :=
  let d := P*z-Q*(z+1)
  if 0 < d && (Q*(z+1)) % d == 0 then some (min z (Q*(z+1)/d)) else none

private theorem recover_endpoint {P Q z w : ℕ} (hq : 0 < Q)
    (h : Q*(z+1)*(w+1)=P*z*w) : fromEndpoint P Q z = some (min z w) := by
  obtain ⟨hd, hm⟩ := linear_other hq h
  have hdvd : P*z-Q*(z+1) ∣ Q*(z+1) := ⟨w,hm.symm⟩
  have hw : Q*(z+1)/(P*z-Q*(z+1)) = w := by
    conv_lhs => lhs; rw [← hm]
    exact Nat.mul_div_cancel_left _ hd
  simp [fromEndpoint,hd,Nat.mod_eq_zero_of_dvd hdvd,hw]

/-- Returns `none` when the hint cannot certify a prime divisor. With Q=1 the
only possible smaller component is 2. The numerator need not be factored. -/
def lastTwo (P Q hint : ℕ) : Option (List ℕ) :=
  if Q = 1 then some [2]
  else if Q % hint == 0 && decide hint.Prime then
    some ((List.range (Nat.log hint (Q*(3*Q)) + 1)).filterMap
      fun e => fromEndpoint P Q (hint^e))
  else none

theorem lastTwo_complete {P Q hint x y : ℕ} {xs : List ℕ}
    (hq : 0 < Q) (hp : Q < P) (hc : P.Coprime Q)
    (hx : IsPrimePow x) (hy : IsPrimePow y) (hxy : x < y)
    (h : Q*(x+1)*(y+1)=P*x*y) (hout : lastTwo P Q hint = some xs) : x ∈ xs := by
  obtain ⟨hxB,hyB⟩ := twoEndpointBounds hq hp hxy h
  unfold lastTwo at hout
  split at hout
  next hQ =>
    have := hx.one_lt
    have he : x=2 := by omega
    simp [← Option.some.inj hout,he]
  next hQ =>
    split at hout
    next hh =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
      obtain ⟨hm,hprime⟩ := hh
      have hQd : Q ∣ x*y := hc.symm.dvd_of_dvd_mul_left
        ⟨(x+1)*(y+1), by simpa only [mul_assoc] using h.symm⟩
      have hd := (Nat.dvd_of_mod_eq_zero hm).trans hQd
      rw [← Option.some.inj hout]
      apply List.mem_filterMap.mpr
      have power {z : ℕ} (hz : IsPrimePow z) (hd : hint ∣ z) : ∃ e, hint^e=z := by
        obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hz
        have he := (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hd)
        exact ⟨e,he ▸ rfl⟩
      rcases hprime.dvd_mul.mp hd with hdx|hdy
      · obtain ⟨e,he⟩ := power hx hdx
        refine ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hprime.one_lt ?_)),?_⟩
        · rw [he]; exact hxy.le.trans hyB
        · rw [he,recover_endpoint hq h,min_eq_left hxy.le]
      · obtain ⟨e,he⟩ := power hy hdy
        refine ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hprime.one_lt ?_)),?_⟩
        · rwa [he]
        · have h' : Q*(y+1)*(x+1)=P*y*x := by simpa only [mul_comm,mul_left_comm,mul_assoc] using h
          rw [he,recover_endpoint hq h',min_eq_right hxy.le]
    next => simp at hout

end OMA.ComponentSearch

#print axioms OMA.ComponentSearch.lastTwo_complete
