import Mathlib

/-! A quartic family for four consecutive factors in Erdős 396.
For t=288v+23 and x=(t²−109)/12, the endpoint is N=(x²−1)/24. -/

namespace OMA.QuarticFour

def t (v : ℕ) := 288*v+23
def a (v : ℕ) := 288*v^2+46*v+1
def x (v : ℕ) := 24*a v+11
def N (v : ℕ) := 24*(a v)^2+22*a v+5
def leftFactor (v : ℕ) := 24*(288*v^2+34*v)+18
def rightFactor (v : ℕ) := 24*(288*v^2+58*v+2)+16

theorem parametrization (v : ℕ) :
    12*x v+109=(t v)^2 ∧ 24*N v+1=(x v)^2 ∧
    leftFactor v+t v=x v+6 ∧ rightFactor v=x v+6+t v := by
  dsimp [t,a,x,N,leftFactor,rightFactor]; constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

private lemma first (v : ℕ) : 24*N v=(24*a v+10)*(24*a v+12) := by
  dsimp [N]; ring

private lemma second (v : ℕ) : 24*(N v-1)=(24*a v+6)*(24*a v+16) := by
  dsimp [N]; ring

private lemma third (v : ℕ) : 24*(N v-2)=(24*a v+4)*(24*a v+18) := by
  dsimp [N]; rw [Nat.add_sub_assoc (by decide : 2≤5)]; ring

private lemma fourth (v : ℕ) : 24*(N v-3)=leftFactor v*rightFactor v := by
  dsimp [N,a,leftFactor,rightFactor]; rw [Nat.add_sub_assoc (by decide : 3≤5)]; ring

private lemma linear (s h l u : ℕ) (hl : l < h) (hu : u < h) (hl0 : 0<l) (hu0 : 0<u)
    (hp : h.Prime) (eq : 12*s=l*u) : ¬h∣s := by
  intro hs
  have hh : h ∣ l*u := eq ▸ (hs.trans (dvd_mul_left s 12))
  obtain h | h := hp.dvd_mul.mp hh
  · exact (Nat.not_dvd_of_pos_of_lt hl0 hl) h
  · exact (Nat.not_dvd_of_pos_of_lt hu0 hu) h

private lemma linear_factors (v p : ℕ) (hp : p.Prime) (hsize : t v+13<p) :
    ¬p∣24*a v+10 ∧ ¬p∣24*a v+6 ∧ ¬p∣24*a v+16 ∧ ¬p∣24*a v+18 := by
  dsimp [t] at hsize
  have ht (a b : ℕ) (ha : 0<a) (hb : 0<b) (ha' : a≤36) (hb' : b≤36) (s : ℕ)
      (hs : 12*s=(288*v+a)*(288*v+b)) : ¬p∣s :=
    linear s p _ _ (by omega) (by omega) (by omega) (by omega) hp hs
  dsimp [a]
  exact ⟨ht 12 34 (by decide) (by decide) (by decide) (by decide) _ (by ring),
    ht 10 36 (by decide) (by decide) (by decide) (by decide) _ (by ring),
    ht 16 30 (by decide) (by decide) (by decide) (by decide) _ (by ring),
    ht 18 28 (by decide) (by decide) (by decide) (by decide) _ (by ring)⟩

private lemma unit_square (p : ℕ) (hp : p.Prime) (hpl : 3 < p) : p^2%24=1 := by
  have h2 : p%2≠0 := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p%3≠0 := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hall : ∀ v : Fin 24, v.val%2≠0 → v.val%3≠0 → v.val^2%24=1 := by decide
  rw [Nat.pow_mod]
  exact hall ⟨p%24,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)

private lemma cofactor_square {p c w k : ℕ} (hp : p.Prime) (hpl : 3<p)
    (h : p*c=24*w+k) : c^2%24=k^2%24 := by
  calc c^2%24 = (p*c)^2%24 := by
          rw [Nat.mul_pow,Nat.mul_mod,unit_square p hp hpl,one_mul,Nat.mod_mod]
    _ = (24*w+k)^2%24 := by rw [h]
    _ = k^2%24 := by
      rw [show (24*w+k)^2=24*(24*w^2+2*w*k)+k^2 by ring,Nat.mul_add_mod_self_left]

private lemma high_of_interval {p q b : ℕ} (hl : 2*(p*b)+p ≤ 2*q) (hu : q < p*b+p) :
    p ≤ 2*(q%p) := by
  have hb : p*b ≤ q := by omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  have hlt : v < p := by omega
  rw [hv,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hlt]
  omega

private lemma local_digit {p c q up down : ℕ}
    (h : 24*q+down*c=p*c^2+up*c) (small : 2*(up+down)*c<p)
    (good : 12<c^2%24 ∨ (c^2%24=12 ∧ down=0) ∨ (c^2%24=0 ∧ up=0 ∧ 0<down*c)) :
    p ≤ 2*(q%p) := by
  let k:=c^2%24
  let b:=c^2/24
  have hsplit : k+24*b=c^2 := Nat.mod_add_div _ _
  have he := congrArg (p*·) hsplit
  have hk : k<24 := Nat.mod_lt _ (by decide)
  change 12<k ∨ (k=12 ∧ down=0) ∨ (k=0 ∧ up=0 ∧ 0<down*c) at good
  rcases good with hhi | ⟨hk12,hd⟩ | ⟨hk0,hu,hv⟩
  · apply high_of_interval (b:=b)
    · have hl := Nat.mul_le_mul_left p (show 13≤k by omega)
      nlinarith only [h,hl,he,small]
    · have hl := Nat.mul_le_mul_left p (show k≤23 by omega)
      nlinarith only [h,hl,he,small]
  · apply high_of_interval (b:=b)
    all_goals rw [hd] at h; simp only [Nat.zero_mul,Nat.add_zero] at h
    all_goals rw [hk12] at he; nlinarith only [h,he,small]
  · have hb : 0<b := by
      by_contra! h0
      have hz : c^2=0 := by omega
      have := Nat.pow_eq_zero.mp hz
      simp_all
    have he' := congrArg (p*·) (Nat.sub_add_cancel (show 1≤b from hb))
    apply high_of_interval (b:=b-1)
    all_goals rw [hu] at h; simp only [Nat.zero_mul,Nat.add_zero] at h
    all_goals rw [hk0] at he; nlinarith only [h,he,he',small,hv]

private lemma root_with_small_correction {p q y z up down w k : ℕ}
    (hp : p.Prime) (hpl : 3<p) (hy : p∣y) (hprod : 24*(p*q)=y*z)
    (hdelta : z+down=y+up) (hy0 : 0<y) (hcut : 2*(up+down)*y<p^2) (hyform : y=24*w+k)
    (g : 12<k^2%24 ∨ (k^2%24=12 ∧ down=0) ∨ (k^2%24=0 ∧ up=0 ∧ 0<down)) :
    p≤2*(q%p) := by
  obtain ⟨c,hc⟩ := hy
  have hc0 : 0<c := Nat.pos_of_ne_zero (fun ch => by rw [ch,Nat.mul_zero] at hc; omega)
  have htq : 24*q=c*z := Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith only [hprod,hc])
  have cors := congrArg (c*·) hdelta
  have hq : 24*q+down*c=p*c^2+up*c := by rw [hc] at cors; nlinarith only [htq,cors]
  have small : 2*(up+down)*c<p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [hc] at hcut
    nlinarith only [hcut]
  apply local_digit hq small
  rw [cofactor_square hp hpl (hc.symm.trans hyform)]
  rcases g with hg | hg | ⟨ha,hb,hc'⟩
  · exact Or.inl hg
  · exact Or.inr (Or.inl hg)
  · exact Or.inr (Or.inr ⟨ha,hb,Nat.mul_pos hc' hc0⟩)

private lemma root_local {p q y z up down w k T : ℕ}
    (hp : p.Prime) (hpl : 3<p) (hy : p∣y) (hprod : 24*(p*q)=y*z)
    (hdelta : z+down=y+up) (hup : up+down≤2*T) (hy0 : 0<y) (hyT : y≤T^2)
    (hcut : 4*T^3<p^2) (hyform : y=24*w+k)
    (g : 12<k^2%24 ∨ (k^2%24=12 ∧ down=0) ∨ (k^2%24=0 ∧ up=0 ∧ 0<down)) :
    p≤2*(q%p) := by
  apply root_with_small_correction hp hpl hy hprod hdelta hy0 _ hyform g
  calc 2*(up+down)*y ≤ 4*T*y := by nlinarith only [Nat.mul_le_mul_right (2*y) hup]
    _ ≤ 4*T*(T^2) := Nat.mul_le_mul_left _ hyT
    _ < p^2 := by nlinarith only [hcut]

private lemma size {v p : ℕ} (hc : 4*(t v)^3<p^2) : t v+13<p := by
  have ht : 23≤t v := by dsimp [t]; omega
  by_contra! hbad
  have h1 := Nat.pow_le_pow_left (show p≤2*t v by omega) 2
  have h2 := Nat.mul_le_mul_right ((t v)^2) (show 1≤t v by omega)
  nlinarith

/-- A prime above the explicit cutoff dividing any one of the four terms
has a high digit in the corresponding quotient. -/
theorem high_cofactor {v p i q : ℕ} (hp : p.Prime) (hcut : 4*(t v)^3 < p^2)
    (hi : i<4) (hq : N v-i=p*q) : p≤2*(q%p) := by
  have hsize := size hcut
  have ht : 23≤t v := by dsimp [t]; omega
  have hpl : 3<p := by omega
  obtain ⟨h1,h5,hn5,hn7⟩ := linear_factors v p hp hsize
  have hyb : 24*a v+12 ≤ (t v)^2 := by
    dsimp [a,t]; ring_nf; omega
  have hleftb : leftFactor v ≤ (t v)^2 := by
    dsimp [leftFactor,t]; ring_nf; omega
  have hrightb : rightFactor v ≤ (t v)^2 := by
    dsimp [rightFactor,t]; ring_nf; omega
  have hdf : leftFactor v+2*t v=rightFactor v := by
    dsimp [leftFactor,rightFactor,t]; ring
  have get {i y z : ℕ} (he : N v-i=p*q) (hf : 24*(N v-i)=y*z) :
      24*(p*q)=y*z ∧ (p∣y ∨ p∣z) := by
    have hh := he ▸ hf
    exact ⟨hh,hp.dvd_mul.mp (hh ▸ (dvd_mul_right p q).trans (dvd_mul_left _ 24))⟩
  interval_cases i
  · obtain ⟨hf,hy⟩ := get hq (by simpa using first v)
    have hd := hy.resolve_left h1
    exact root_local (y:=24*a v+12) (z:=24*a v+10) (up:=0) (down:=2) (k:=12)
      hp hpl hd (by rw [hf]; ring) (by omega) (by omega) (by omega) hyb hcut rfl (by decide)
  · obtain ⟨_,hy⟩ := get hq (second v)
    exact (hn5 (hy.resolve_left h5)).elim
  · obtain ⟨hf,hy⟩ := get hq (third v)
    exact root_local (y:=24*a v+4) (z:=24*a v+18) (up:=14) (down:=0) (k:=4)
      hp hpl (hy.resolve_right hn7) hf (by omega) (by omega) (by omega)
      (by omega) hcut rfl (by decide)
  · obtain ⟨hf,hy | hy⟩ := get hq (fourth v)
    · exact root_local (y:=leftFactor v) (z:=rightFactor v) (up:=2*t v) (down:=0) (k:=18)
        hp hpl hy hf (by omega) (by omega) (by dsimp [leftFactor]; omega)
        hleftb hcut rfl (Or.inr (Or.inl ⟨by decide,rfl⟩))
    · exact root_local (y:=rightFactor v) (z:=leftFactor v) (up:=0) (down:=2*t v) (k:=16)
        hp hpl hy (by rw [hf]; ring) (by omega) (by omega) (by dsimp [rightFactor]; omega)
        hrightb hcut rfl (Or.inl (by decide))

private theorem root_carry {p q i : ℕ} (hp : p.Prime) (hi : i < p)
    (hd : p ≤ 2*(q%p)) : p ∣ (p*q+i).centralBinom := by
  let N := p*q+i
  let B := max 3 (Nat.log p (N+N)+1)
  have he : 2 ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr ⟨by decide,by dsimp [B]; omega⟩
  have hmod : N%(p^2)=p*(q%p)+i := by
    have hsmall : p*(q%p)+i < p*p := by
      have hq := Nat.mod_lt q hp.pos
      have hu := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
      nlinarith
    have hrepr : N=(p^2)*(q/p)+(p*(q%p)+i) := by
      have hquot := congrArg (p*·) (Nat.mod_add_div q p)
      dsimp [N]; nlinarith only [hquot]
    rw [hrepr,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by simpa [pow_two] using hsmall)]
  have hcarry : p^2 ≤ N%p^2 + N%p^2 := by
    rw [hmod]; have h := Nat.mul_le_mul_left p hd; nlinarith
  have hcard : 0 < ((Finset.Ico 1 B).filter (fun j => p^j ≤ N%p^j + N%p^j)).card :=
    Finset.card_pos.mpr ⟨2,Finset.mem_filter.mpr ⟨he,hcarry⟩⟩
  have hval : 1 ≤ N.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (b:=B) (by dsimp [B]; omega)]
    exact hcard
  simpa using (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)).2 hval

/-- A prime that meets the high cofactor criterion at each divisible term suffices
for the entire four-term descending factorial. -/
theorem safe_of_high {v p : ℕ} (hp : p.Prime) (hpl : 4<p)
    (high : ∀ i q, i<4 → N v-i=p*q → p≤2*(q%p)) :
    ((N v).descFactorial 4).factorization p ≤ (N v).centralBinom.factorization p := by
  classical
  have hN : 4<N v := by dsimp [N]; omega
  rw [Nat.descFactorial_eq_prod_range,Nat.factorization_prod_apply (fun i hi => by
    have := Finset.mem_range.mp hi; omega)]
  by_cases h : ∃ i < 4, p ∣ N v-i
  · obtain ⟨i,hi,⟨q,hq⟩⟩ := h
    have hc := high i q hi hq
    have hdq : ¬p∣q := by
      intro hd; rw [Nat.mod_eq_zero_of_dvd hd] at hc; omega
    have hq0 : q≠0 := by intro hz; simp [hz] at hq; omega
    have hrepr : N v=p*q+i := by omega
    have hmod : N v%p=i := by rw [hrepr,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hone : (N v-i).factorization p = 1 := by
      rw [hq,Nat.factorization_mul hp.ne_zero hq0,Finsupp.add_apply,hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hdq,Nat.add_zero]
    rw [Finset.sum_eq_single i,hone]
    · apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
      simpa only [pow_one,hrepr] using root_carry hp (by omega : i<p) hc
    · intro j hj hji
      have hj4 := Finset.mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      rintro ⟨z,hz⟩
      have hre : N v=p*z+j := by omega
      rw [hre,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)] at hmod
      exact hji hmod
    · intro hn; exact (hn (Finset.mem_range.mpr hi)).elim
  · rw [Finset.sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      h ⟨i,Finset.mem_range.mp hi,hd⟩))]
    exact Nat.zero_le _

/-- Large primes satisfy the full valuation required by all four consecutive offsets. -/
theorem large_prime_safe {v p : ℕ} (hp : p.Prime) (hcut : 4*(t v)^3 < p^2) :
    ((N v).descFactorial 4).factorization p ≤ (N v).centralBinom.factorization p := by
  have ht : 23≤t v := by dsimp [t]; omega
  have := size hcut
  exact safe_of_high hp (by omega) (fun _ _ hi hq => high_cofactor hp hcut hi hq)

/-- An endpoint-only cutoff. The equivalent real scale is 64 times N to the 3/8. -/
theorem large_prime_safe_at_endpoint {v p : ℕ} (hp : p.Prime)
    (h : 64^8*(N v)^3 < p^8) :
    ((N v).descFactorial 4).factorization p ≤ (N v).centralBinom.factorization p := by
  apply large_prime_safe hp
  have ht := (parametrization v).1
  have hn := (parametrization v).2.1
  have hx0 : 35 ≤ x v := by dsimp [x,a]; omega
  have hn0 : 1 ≤ N v := by dsimp [N]; omega
  have h1 : (t v)^2 ≤ 16*x v := by omega
  have h2 : (x v)^2 ≤ 25*N v := by omega
  have cap : (4*(t v)^3)^4 ≤ 64^8*(N v)^3 := calc
    _ = 4^4*((t v)^2)^6 := by ring
    _ ≤ 4^4*(16*x v)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (4^4*16^6)*((x v)^2)^3 := by ring
    _ ≤ (4^4*16^6)*(25*N v)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = (4^4*16^6*25^3)*(N v)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  by_contra! hbad
  have h4 := Nat.pow_le_pow_left hbad 4
  have he : (p^2)^4 = p^8 := by ring
  omega

/-- For the first three shifts, the differences of the paired factors are constant.
Consequently a linear cutoff in t suffices already on the original quartic. -/
theorem first_three {v p i q : ℕ} (hp : p.Prime) (hcut : 2*t v < p)
    (hi : i<3) (hq : N v-i=p*q) : p≤2*(q%p) := by
  have ht : 23≤t v := by dsimp [t]; omega
  have hpl : 3<p := by omega
  obtain ⟨h1,h5,hn5,hn7⟩ := linear_factors v p hp (by omega)
  have hsq := Nat.pow_lt_pow_left hcut (by decide : (2:ℕ)≠0)
  have b1 : 4*(24*a v+12) ≤ (2*t v)^2 := by dsimp [a,t]; ring_nf; omega
  have b2 : 28*(24*a v+4) ≤ (2*t v)^2 := by dsimp [a,t]; ring_nf; omega
  have get {i y z : ℕ} (he : N v-i=p*q) (hf : 24*(N v-i)=y*z) :
      24*(p*q)=y*z ∧ (p∣y ∨ p∣z) := by
    have hh := he ▸ hf
    exact ⟨hh,hp.dvd_mul.mp (hh ▸ (dvd_mul_right p q).trans (dvd_mul_left _ 24))⟩
  interval_cases i
  · obtain ⟨hf,hy⟩ := get hq (by simpa using first v)
    exact root_with_small_correction (y:=24*a v+12) (z:=24*a v+10) (up:=0) (down:=2) (k:=12)
      hp hpl (hy.resolve_left h1) (by rw [hf]; ring) (by omega) (by omega)
      (b1.trans_lt hsq) rfl (by decide)
  · obtain ⟨_,hy⟩ := get hq (second v)
    exact (hn5 (hy.resolve_left h5)).elim
  · obtain ⟨hf,hy⟩ := get hq (third v)
    exact root_with_small_correction (y:=24*a v+4) (z:=24*a v+18) (up:=14) (down:=0) (k:=4)
      hp hpl (hy.resolve_right hn7) hf (by omega) (by omega)
      (b2.trans_lt hsq) rfl (by decide)

end OMA.QuarticFour
#print axioms OMA.QuarticFour.large_prime_safe_at_endpoint
#print axioms OMA.QuarticFour.large_prime_safe
