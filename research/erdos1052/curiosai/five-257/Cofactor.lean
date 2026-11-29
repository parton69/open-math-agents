import TerminalBlock

/-! A Fermat witness for the unresolved factorization of (257^1024+1)/2. -/
namespace OMA.UnitaryForest

def runResidue (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,x,e,a => (e,a)
  | f+1,x,e,a => runResidue m f ((x*x)%m) (e/2) (if e%2=1 then (a*x)%m else a)

theorem runResidue_sound (m f x e a : ℕ) :
    let r := runResidue m f x e a
    r.1=0 → (r.2:ZMod m)=(a:ZMod m)*(x:ZMod m)^e := by
  induction f generalizing x e a with
  | zero =>
    simp only [runResidue]
    rintro rfl
    simp
  | succ f ih =>
    simp only [runResidue]
    intro h
    rw [ih _ _ _ h,ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
    split_ifs with he
    · rw [ZMod.natCast_mod,Nat.cast_mul,show e=2*(e/2)+1 by omega]
      rw [show (2*(e/2)+1)/2=e/2 by omega,pow_succ]
      ring
    · congr 1
      congr 1
      omega

abbrev cofactor : ℕ := (257^1024+1)/2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cofactor_composite : ¬cofactor.Prime := by
  let r := runResidue cofactor 8197 2 (cofactor-1) 1
  have hc : r.1=0 ∧ r.2<cofactor ∧ r.2≠1 := by decide +kernel
  have h := runResidue_sound cofactor 8197 2 (cofactor-1) 1 hc.1
  intro hp
  have : Fact cofactor.Prime := ⟨hp⟩
  have hn : (2:ZMod cofactor) ≠0 := by
    intro h2
    have hd := (ZMod.natCast_eq_zero_iff 2 cofactor).mp (by simpa using h2)
    exact (by decide : ¬cofactor∣2) hd
  have hpw := ZMod.pow_card_sub_one_eq_one hn
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul,hpw] at h
  have hv := congrArg ZMod.val h
  change (r.2 : ZMod cofactor).val = _ at hv
  rw [ZMod.val_natCast_of_lt hc.2.1,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp.one_lt] at hv
  exact hc.2.2 hv

#print axioms cofactor_composite
end OMA.UnitaryForest
