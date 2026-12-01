/-
A prime-specific linear refinement in the smaller-prime offset-four family.
Prepared for Maurizio Parton, 30 November 2026. Apache-2.0.
The reusable divisor bridge and small-offset localization are imported from SmallOffset.lean.
-/
import IannucciBound
import SmallOffset

namespace WeirdAbundance.PrimeFourGap
set_option maxHeartbeats 4000000

/-- The two largest block-free excesses for M = 40v+15 have composite q
when v is positive; primality removes both and improves the linear term. -/
theorem prime_four_gap_bound (v q : ℕ) (hv : 1 ≤ v) (hq : q.Prime) (hqodd : Odd q)
    (E : ℤ)
    (hE : E = (40*(v : ℤ)+15)*(40*(v : ℤ)+20)-4*(q : ℤ))
    (hepos : 0 < E) (hlt : E < (q : ℤ))
    (hfree : BlockFree (40*(v : ℤ)+15) (40*(v : ℤ)+19) q E) :
    5*E ≤ (40*(v : ℤ)+15)^2-21*(40*(v : ℤ)+15)-110 := by
  let M : ℤ := 40*(v : ℤ)+15
  let p : ℤ := 40*(v : ℤ)+19
  have hvz : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have hM : 55 ≤ M := by dsimp [M]; omega
  have hp : p = M+4 := by dsimp [p,M]; ring
  have hp0 : 0 < p := by omega
  have hEp : E = M*(p+1)-4*(q : ℤ) := by
    dsimp [M,p]
    nlinarith only [hE]
  have hfive : 5*E < M*(p+1) := by linarith only [hEp,hlt]
  have hEMp : E < M*p := by
    have hprod : 0 ≤ M*(4*p-1) := mul_nonneg (by omega) (by omega)
    nlinarith only [hfive,hprod]
  let e : ℤ := p-E%p
  let t : ℤ := E/p+1
  have hrem0 : 0 ≤ E%p := Int.emod_nonneg _ hp0.ne'
  have hremp : E%p < p := Int.emod_lt_of_pos _ hp0
  have hdiv0 : 0 ≤ E/p := Int.ediv_nonneg hepos.le hp0.le
  have hdivM : E/p < M := Int.ediv_lt_of_lt_mul hp0 (by simpa [mul_comm] using hEMp)
  have hmodid := Int.emod_add_mul_ediv E p
  have hremM : M < E%p := by
    by_contra hn
    apply hfree
    refine ⟨E%p,E/p,0,hrem0,by omega,hdiv0,by omega,by omega,by omega,?_⟩
    change E = E%p + E/p*p + 0*(q : ℤ)
    nlinarith only [hmodid]
  have he0 : 1 ≤ e := by dsimp [e]; omega
  have he3 : e ≤ 3 := by dsimp [e]; omega
  have het : E = t*p-e := by dsimp [t,e]; nlinarith only [hmodid]
  have htupper : t ≤ 8*(v : ℤ)+3 := by
    by_contra hn
    have hm : 0 ≤ (t-(8*(v : ℤ)+4))*p := mul_nonneg (by omega) hp0.le
    dsimp [M,p] at hfive hm het
    nlinarith only [hfive,hm,het,he3,hvz]
  obtain ⟨w,hw⟩ := hqodd
  have hqeq : (q : ℤ) = 2*(w : ℤ)+1 := by exact_mod_cast hw
  let z : ℤ := 200*(v : ℤ)^2+175*(v : ℤ)+37-(w : ℤ)
  have hE8 : E = 8*z := by dsimp [z]; nlinarith only [hE,hqeq]
  have hdiv8 : ∃ r : ℤ, 3*t-e = 8*r := by
    refine ⟨z-5*(v : ℤ)*t-2*t,?_⟩
    dsimp [p] at het
    nlinarith only [het,hE8]
  by_contra hn
  have hlarge : (8*(v : ℤ)-2)*p-2 < E := by
    dsimp [p]
    nlinarith only [hn]
  have htlower : 8*(v : ℤ)-2 ≤ t := by
    by_contra ht
    have hm : 0 ≤ (8*(v : ℤ)-3-t)*p := mul_nonneg (by omega) hp0.le
    nlinarith only [hm,het,he0,hlarge,hp0]
  obtain ⟨r,hr⟩ := hdiv8
  have cases : (t = 8*(v : ℤ)-2 ∧ e=2) ∨
      (t = 8*(v : ℤ)+1 ∧ e=3) ∨ (t = 8*(v : ℤ)+3 ∧ e=1) := by
    have hjlo : -2 ≤ t-8*(v : ℤ) := by omega
    have hjhi : t-8*(v : ℤ) ≤ 3 := by omega
    interval_cases hj : t-8*(v : ℤ) <;> interval_cases e <;> omega
  rcases cases with ⟨ht,he⟩ | ⟨ht,he⟩ | ⟨ht,he⟩
  · rw [ht,he] at het
    linarith only [het,hlarge]
  · have qfacZ : (q : ℤ) = (2*(v : ℤ)+1)*(160*(v : ℤ)+71) := by
      rw [ht,he] at het
      dsimp [p] at het
      nlinarith only [het,hE]
    have qfac : q = (2*v+1)*(160*v+71) := by exact_mod_cast qfacZ
    rw [qfac] at hq
    exact Nat.not_prime_mul (by omega) (by omega) hq
  · have qfacZ : (q : ℤ) = (2*(v : ℤ)+1)*(160*(v : ℤ)+61) := by
      rw [ht,he] at het
      dsimp [p] at het
      nlinarith only [het,hE]
    have qfac : q = (2*v+1)*(160*v+61) := by exact_mod_cast qfacZ
    rw [qfac] at hq
    exact Nat.not_prime_mul (by omega) (by omega) hq

lemma power_four_class (r : ℕ) : ∃ v : ℕ, (2 : ℕ)^(4*(r+1)) = 40*v+16 := by
  induction r with
  | zero => exact ⟨0, by norm_num⟩
  | succ r ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨16*v+6,?_⟩
    rw [show 4*(r+1+1) = 4*(r+1)+4 by omega, pow_add, hv]
    norm_num
    ring

open Finset

/-- A prime-specific refinement for p = 2^(k+1)+3 when k+1 is a multiple
of four and at least eight. The two extremal candidate q values are composite. -/
theorem weird_four_gap_linear (k p q : ℕ) (hk : 7 ≤ k) (hdiv4 : 4 ∣ k+1)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2^k*p*q).Weird) (hpform : p = 2^(k+1)+3) :
    5*((∑ x ∈ (2^k*p*q).divisors, (x : ℤ))-2*((2^k*p*q : ℕ) : ℤ)) ≤
      ((2 : ℤ)^(k+1)-1)^2-21*((2 : ℤ)^(k+1)-1)-110 := by
  let M : ℤ := (2 : ℤ)^(k+1)-1
  let E : ℤ := (∑ x ∈ (2^k*p*q).divisors, (x : ℤ))-2*((2^k*p*q : ℕ) : ℤ)
  have data := SmallOffset.weird_arithmetic_data k p q (by omega) hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ)-M ∧ Even ((p : ℤ)-M) ∧ (p : ℤ)-M < M ∧
    E = M*((p : ℤ)+1)-((p : ℤ)-M)*(q : ℤ) ∧ 0 < E ∧ BlockFree M p q E at data
  obtain ⟨hM,_,hd,_,hdM,hE,hepos,hfree⟩ := data
  have hpformZ : (p : ℤ) = (2 : ℤ)^(k+1)+3 := by exact_mod_cast hpform
  have hpM : (p : ℤ) = M+4 := by dsimp [M]; omega
  have hd4 : (p : ℤ)-M=4 := by omega
  have hTlarge : 256 ≤ (2 : ℕ)^(k+1) := by
    calc
      256 = (2 : ℕ)^8 := by norm_num
      _ ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hMlarge : 255 ≤ M := by
    have hZ : (256 : ℤ) ≤ (2 : ℤ)^(k+1) := by exact_mod_cast hTlarge
    dsimp [M]
    omega
  have hsmall : ((p : ℤ)-M)*((p : ℤ)-M-2) ≤ M := by rw [hd4]; norm_num; omega
  have hsmallE := (SmallOffset.weird_small_offset k p q (by omega) hp hq hpodd hqodd hpq hw hsmall).1
  change E < (q : ℤ) at hsmallE
  obtain ⟨r,hr⟩ := hdiv4
  have hrpos : 0 < r := by omega
  obtain ⟨v,hvpow⟩ := power_four_class (r-1)
  have hexp : 4*(r-1+1) = k+1 := by omega
  rw [hexp] at hvpow
  have hv1 : 1 ≤ v := by omega
  have hvpowZ : (2 : ℤ)^(k+1)=40*(v : ℤ)+16 := by exact_mod_cast hvpow
  have hm40Z : M = 40*(v : ℤ)+15 := by dsimp [M]; omega
  have hp40Z : (p : ℤ) = 40*(v : ℤ)+19 := by omega
  have heparam : E = (40*(v : ℤ)+15)*(40*(v : ℤ)+20)-4*(q : ℤ) := by
    rw [hm40Z,hp40Z] at hE
    nlinarith only [hE]
  have hfparam : BlockFree (40*(v : ℤ)+15) (40*(v : ℤ)+19) q E := by
    rw [←hm40Z,←hp40Z]
    exact hfree
  have bound := prime_four_gap_bound v q hv1 hq hqodd E heparam hepos hsmallE hfparam
  change 5*E ≤ M^2-21*M-110
  rw [hm40Z]
  exact bound

end WeirdAbundance.PrimeFourGap
