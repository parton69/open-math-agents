import Mathlib

/-! Arithmetic certificates for the consecutive triple
`N = ((840t+391)^2-1)/840`, `N-1`, `N-2`. -/

namespace OMA.ConsecutiveQuadratics

/-- If a positive fraction of `p` remains after subtracting `p*b`, its residue is high. -/
private lemma high_of_interval {p q b : ℕ}
    (hl : 2*(p*b)+p ≤ 2*q) (hu : q < p*b+p) : p ≤ 2*(q%p) := by
  have hb : p*b ≤ q := by omega
  have hr : q-p*b < p := by omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  have hvr : v < p := by omega
  rw [hv,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hvr]
  omega

/-- Exact one-digit bound independent of primality. The two signed corrections are
written with natural numbers to keep the quotient and its least digit executable. -/
theorem high_digit {p c q u v : ℕ}
    (h : 840*q+2*v*c=p*c^2+2*u*c)
    (hsmall : 4*(u+v)*c < p)
    (hgood : 420 < c^2%840 ∨ (c^2%840=0 ∧ u=0 ∧ 0<v*c)) :
    p ≤ 2*(q%p) := by
  let k := c^2%840
  let b := c^2/840
  have hsplit : k+840*b=c^2 := Nat.mod_add_div _ _
  have ebb := congrArg (p*·) hsplit
  change 420<k ∨ (k=0 ∧ u=0 ∧ 0<v*c) at hgood
  have hk : k < 840 := Nat.mod_lt _ (by decide)
  rcases hgood with hh|⟨h0,hu,hv⟩
  · apply high_of_interval (b:=b)
    · have e := Nat.mul_le_mul_left p (show 421 ≤ k by omega)
      nlinarith only [e,h,hsmall,ebb]
    · have e := Nat.mul_le_mul_left p (show k ≤ 839 by omega)
      nlinarith only [e,h,hsmall,ebb]
  · have hb : 0 < b := by
      by_contra! hb
      have hz : c^2=0 := by omega
      have := Nat.pow_eq_zero.mp hz
      simp_all
    have he := congrArg (p*·) (Nat.sub_add_cancel (show 1≤b from hb))
    apply high_of_interval (b:=b-1)
    all_goals rw [hu] at h; simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at h
    all_goals nlinarith only [h,hsmall,ebb,he,h0,hv]

/-- At a nearby endpoint, a large first digit of the cofactor forces a carry at
position two. Kummer's formula then gives a factor of `p` in the middle binomial. -/
theorem root_carry {p q i : ℕ} (hp : p.Prime) (hi : i < p)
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

-- The six signed roots appear in the order 1,-1,29,-29,41,-41. For all the
-- occurring residues `k`, strict comparison with 420 suffices; zero is good at negative roots.
def residues : List (ℕ × Bool) := [(390,false),(392,true),(362,false),(420,true),(350,false),(432,true)]

def rootBad (a : ℕ) (s : ℕ × Bool) : Bool :=
  let k := ((s.1 * a^11)^2)%840
  if k=0 then !s.2 else k ≤ 420

def units : List ℕ := (List.range 840).filter fun a => (a.gcd 840)==1

theorem unit_table : units.length=192 ∧
    residues.map (fun s => (units.filter (fun a => rootBad a s)).length) = [64,0,64,0,0,32] := by
  decide +kernel

theorem inverse_table : ∀ a : Fin 840, (a.val.gcd 840)=1 → a.val^12%840=1 := by
  decide +kernel

end OMA.ConsecutiveQuadratics

#print axioms OMA.ConsecutiveQuadratics.high_digit
#print axioms OMA.ConsecutiveQuadratics.root_carry
#print axioms OMA.ConsecutiveQuadratics.unit_table
