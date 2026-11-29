import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! A new prime congruent to two modulo three in each successive odd prime-power layer.
The valuation argument extends the CurioSAI 257 calculation and uses ordinary LTE. -/
namespace OMA.BinaryLayers

private theorem two_mod_three_has_prime {m : ℕ} (hr : m%3=2) :
    ∃ p, p.Prime ∧ p∣m ∧ p%3=2 := by
  have h0 : m≠0 := by omega
  by_contra! h
  have ind (xs : List ℕ) (hx : ∀ q∈xs, q%3=1) : xs.prod%3=1 := by
    induction xs with
    | nil => decide
    | cons q ys ih =>
      rw [List.prod_cons,Nat.mul_mod,hx q List.mem_cons_self,ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
  have hm := ind m.primeFactorsList (fun q hq => by
    have hd:=Nat.dvd_of_mem_primeFactorsList hq
    have h1:=h q (Nat.prime_of_mem_primeFactorsList hq) hd
    have h3 : ¬3∣q := fun d => by have := (d.trans hd);omega
    omega)
  rw [Nat.prod_primeFactorsList h0] at hm
  omega

/-- Even bases which are one modulo three acquire a new prime congruent to two modulo
three at each raising to z, provided z itself is two modulo three and divides x+1. -/
theorem layer_prime {x z : ℕ} (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2)
    (hx2 : Even x) (hx3 : x%3=1) (hdiv : z∣x+1) :
    ∃ q, q.Prime ∧ q%3=2 ∧ q≠z ∧ q∣x^z+1 ∧ ¬q∣x+1 := by
  letI : Fact z.Prime := ⟨hz⟩
  have zo:=hz.odd_of_ne_two hz2
  have zd : x+1 ∣ x^z+1 := by simpa using zo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨k,hk⟩ := zd
  have k0 : k≠0 := by intro he;rw [he,mul_zero] at hk;omega
  have xv (p : ℕ) (hp : p.Prime) (p2 : p≠2) (hpdiv : p∣x+1) :
      padicValNat p k=padicValNat p z := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hpx : ¬p∣x := by
      intro hh
      have h1 := (Nat.dvd_add_right hh).mp hpdiv
      exact hp.not_dvd_one h1
    have h := padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) (hp.odd_of_ne_two p2) hpdiv hpx zo
    rw [one_pow,hk] at h
    rw [padicValNat.mul (Nat.succ_ne_zero x) k0] at h
    exact Nat.add_left_cancel h
  have vk : padicValNat z k=1 := by rw [xv z hz hz2 hdiv,padicValNat.self hz.one_lt]
  have zk : z∣k := by
    have hv:=pow_padicValNat_dvd (p:=z) (n:=k)
    rwa [vk,pow_one] at hv
  obtain ⟨c,hc⟩:=zk
  have c0 : c≠0 := fun hh=> k0 (by simp [hc,hh])
  have zc : ¬z∣c := by
    rw [hc,padicValNat.mul hz.ne_zero c0,padicValNat.self hz.one_lt] at vk
    exact fun h => by have := one_le_padicValNat_of_dvd c0 h;omega
  have xz3 : x^z%3=1 := by rw [Nat.pow_mod,hx3,one_pow];decide
  have hc3 : c%3=2 := by
    have e:=congrArg (·%3) hk
    change (x^z+1)%3=((x+1)*k)%3 at e
    rw [show (x^z+1)%3=2 by omega,hc,Nat.mul_mod (x+1) (z*c),
      show (x+1)%3=2 by omega,Nat.mul_mod z c,hz3] at e
    omega
  obtain ⟨q,hq,hqc,hq3⟩:=two_mod_three_has_prime hc3
  have qz : q≠z := fun e => zc (e ▸ hqc)
  have qk : q∣k := hqc.trans (hc ▸ dvd_mul_left _ _)
  have qfull : q∣x^z+1 := qk.trans (hk ▸ dvd_mul_left _ _)
  have q2 : q≠2 := by
    intro e
    have hd : 2∣x^z := (even_iff_two_dvd.mp hx2).trans (dvd_pow_self x hz.ne_zero)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hd).mp (e ▸ qfull))
  refine ⟨q,hq,hq3,qz,qfull,?_⟩
  intro hqx
  haveI : Fact q.Prime := ⟨hq⟩
  have vq := xv q hq q2 hqx
  have nd : ¬q∣z := fun h => qz ((Nat.prime_dvd_prime_iff_eq hq hz).mp h)
  rw [padicValNat.eq_zero_of_not_dvd nd] at vq
  have := one_le_padicValNat_of_dvd k0 qk
  omega

end OMA.BinaryLayers
#print axioms OMA.BinaryLayers.layer_prime
