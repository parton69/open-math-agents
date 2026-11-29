import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R2
import Mathlib

/-!
# The odd dyadic exponents below nineteen

Subbarao, Cook, Newberry and Weber (1972) studied exponents through ten. The proof
through eleven and the fixed-exponent checker for thirteen follow @Denyven (#69885)
and @mijuny (#71501), with @ChristFollower873461 (#62489), @Salofe's Euler product
(#60352), and Mikko Nyman's valuation identity. CurioSAI Lab's sorted odd-component
search supplies the missing exponent twelve. It tracks forced bases from the reduced
denominator and bounds their possible prime powers using abundancy and the dyadic
budget. The last two components determine each other through a linear equation.
-/

section
open Finset
namespace UnitaryComponentBounds

theorem slope {x y : ℕ} (h : x ≤ y) : (y+1)*x ≤ (x+1)*y := by
  nlinarith only [h]

/-- Replacing individual denominators by lower bounds increases the product
of the abundancy factors (x+1)/x. Cross-multiplication also covers zero. -/
theorem family_ratio {ι : Type*} (U : Finset ι) (small big : ι → ℕ)
    (h : ∀ i ∈ U, small i ≤ big i) :
    (∏ i ∈ U, (big i+1)) * (∏ i ∈ U, small i) ≤
    (∏ i ∈ U, (small i+1)) * (∏ i ∈ U, big i) := by
  have both : (∏ i ∈ U, (big i+1)*small i) ≤ (∏ i ∈ U, (small i+1)*big i) :=
    Finset.prod_le_prod' (fun i hi => slope (h i hi))
  simpa only [Finset.prod_mul_distrib] using both

theorem next_balance {N D x E P Q : ℕ} (pos : 0<D)
    (bal : D*((E+1)*((x+1)*P)) = N*(E*(x*Q))) :
    let g := (D*(x+1)).gcd (N*x)
    (D*(x+1)/g).Coprime (N*x/g) ∧
      (D*(x+1)/g)*((E+1)*P) = (N*x/g)*(E*Q) := by
  let u := D*(x+1)
  let v := N*x
  let g := u.gcd v
  have hu : 0<u := Nat.mul_pos pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have old : u*((E+1)*P) = v*(E*Q) := calc
    _ = D*((E+1)*((x+1)*P)) := by dsimp [u]; ring
    _ = N*(E*(x*Q)) := bal
    _ = _ := by dsimp [v]; ring
  change (u/g).Coprime (v/g) ∧ (u/g)*((E+1)*P) = (v/g)*(E*Q)
  refine ⟨Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    ((u/g)*((E+1)*P))*g = ((u/g)*g)*((E+1)*P) := by ring
    _ = u*((E+1)*P) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u v)]
    _ = v*(E*Q) := old
    _ = ((v/g)*g)*(E*Q) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
    _ = ((v/g)*(E*Q))*g := by ring

end UnitaryComponentBounds

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

structure State where
  num : ℕ
  den : ℕ
  low : ℕ
  used : ℕ
  weight : ℕ
deriving DecidableEq, Repr

def State.next (s : State) (x : ℕ) : State :=
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  ⟨v/g,u/g,x+2,s.used*x,s.weight+(x+1).factorization 2⟩

structure Witness (s : State) (a : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) : Prop where
  den_pos : 0 < s.den
  reduced : s.den.Coprime s.num
  even_exp : 0 < a
  used_odd : Odd s.used
  prime : ∀ p ∈ U, p.Prime
  odd : ∀ p ∈ U, p ≠ 2
  exponent : ∀ p ∈ U, 0 < e p
  lower : ∀ p ∈ U, s.low ≤ p^(e p)
  free : ∀ p ∈ U, p.Coprime s.used
  balance : s.den*((2^a+1)*(∏ p ∈ U, (p^(e p)+1))) = s.num*(2^a*(∏ p ∈ U, p^(e p)))
  weight : a+1 = s.weight + ∑ p ∈ U, (p^(e p)+1).factorization 2

theorem Witness.positive {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U) :
    0 < p^(e p) := pow_pos (w.prime p hp).pos _

theorem Witness.weight_floor {s a U e} (w : Witness s a U e) : s.weight+U.card-1 ≤ a := by
  have count : U.card ≤ ∑ p ∈ U,(p^(e p)+1).factorization 2 := by
    calc
      _ = ∑ _p ∈ U, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        Nat.prime_two.factorization_pos_of_dvd (by omega)
          (even_iff_two_dvd.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow.add_one))
  have := w.weight
  omega

theorem Witness.next_of_min {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U)
    (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : Witness (s.next (p^(e p))) a (U.erase p) e := by
  let x := p^(e p)
  have xo : Odd x := ((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow
  have prod := Finset.mul_prod_erase U (fun q => q^(e q)) hp
  have shifted := Finset.mul_prod_erase U (fun q => q^(e q)+1) hp
  have summed := Finset.add_sum_erase U (fun q => (q^(e q)+1).factorization 2) hp
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  have hd : 0<u := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hd
  have old : s.den*((2^a+1)*((x+1)*(∏ q ∈ U.erase p,(q^(e q)+1)))) =
      s.num*(2^a*(x*(∏ q ∈ U.erase p,q^(e q)))) := by
    dsimp only [x]
    rw [shifted,prod,w.balance]
  have transferred := next_balance w.den_pos old
  have ex : p ∣ x := dvd_pow_self p (w.exponent p hp).ne'
  refine ⟨Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left u v)) hg,transferred.1,w.even_exp,
    w.used_odd.mul xo,?_,?_,?_,?_,?_,transferred.2,?_⟩
  · exact fun q hq => w.prime q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.odd q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.exponent q (Finset.mem_of_mem_erase hq)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have minq : x ≤ q^(e q) := least q mem
    have neq : x ≠ q^(e q) := by
      intro eq
      have dvd : p ∣ q^(e q) := eq ▸ ex
      exact ne ((Nat.prime_dvd_prime_iff_eq (w.prime p hp) (w.prime q mem)).mp
        ((w.prime p hp).dvd_of_dvd_pow dvd)).symm
    have qo : Odd (q^(e q)) := ((w.prime q mem).odd_of_ne_two (w.odd q mem)).pow
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := qo
    change x+2 ≤ q^(e q)
    omega
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    exact (w.free q mem).mul_right (((Nat.coprime_primes (w.prime q mem) (w.prime p hp)).mpr ne).pow_right _)
  · change a+1 = s.weight+(x+1).factorization 2 + _
    have wt := w.weight
    dsimp only [x] at *
    omega

end UnitaryComponentSearch

open Finset

namespace OddUnitaryComponents

/- The Euler identity below is from @Salofe, open-math-agents #60352. -/
theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring



private theorem two_mem {n : ℕ} (hn : n ≠ 0) (hcard : 2 ≤ n.primeFactors.card)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  by_contra h
  have even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have odd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (show p ≠ 2 by rintro rfl; exact h hp)
    simpa only [add_comm] using even_iff_two_dvd.mp (odd.pow (n := n.factorization p)).add_one
  have powDiv : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2)
      (fun p => 1 + p ^ n.factorization p) even
  have double : 2 * 2 ∣ 2 * n := (pow_dvd_pow 2 hcard).trans (balance ▸ powDiv)
  exact h (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) double, hn⟩)

/-- All variables used by a search over unchosen odd prime bases. -/
structure BaseData (n k : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) : Prop where
  card : U.card = k
  exp_pos : 0 < a
  prime_data : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ 0 < e p
  ordinary : n = 2 ^ a * ∏ p ∈ U, p ^ e p
  valuation : a + 1 = ∑ p ∈ U, (p ^ e p + 1).factorization 2
  balance : (2 ^ a + 1) * ∏ p ∈ U, (p ^ e p + 1) =
    2 * (2 ^ a * ∏ p ∈ U, p ^ e p)

theorem bases_of_balance {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hc : n.primeFactors.card = k + 1)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2) := by
  classical
  let a := n.factorization 2
  let P := n.primeFactors.erase 2
  let part := fun p : ℕ => p ^ n.factorization p
  have hm : 2 ∈ n.primeFactors := two_mem hn (by omega) balance
  have h2 := Nat.mem_primeFactors.mp hm
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn h2.2.1
  have size : P.card = k := by rw [show P = n.primeFactors.erase 2 by rfl, card_erase_of_mem hm, hc]; omega
  have facts {p : ℕ} (hp : p ∈ P) :
      p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨pr,ne,pr.factorization_pos_of_dvd hn dvd⟩
  have ordinary : 2 ^ a * ∏ p ∈ P, part p = n := by
    exact (mul_prod_erase n.primeFactors part hm).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  have shifted : (2^a+1) * ∏ p ∈ P, (part p+1) = 2*n := by
    simpa only [P,part,a,Nat.add_comm] using
      (mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hm).trans balance
  have nodvd : ¬ 2 ∣ 2^a+1 := by
    obtain ⟨b,hb⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]
    omega
  have v := congrArg (fun t : ℕ => t.factorization 2) shifted
  change ((2^a+1) * ∏ p ∈ P, (part p+1)).factorization 2 = (2*n).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (by intros; positivity)),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_prod (by intros; positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,zero_add] at v
  refine ⟨size, ha, (fun _ hp => facts hp), ordinary.symm, ?_,
    shifted.trans (congrArg (2 * ·) ordinary.symm)⟩
  change a + 1 = ∑ p ∈ P, (part p + 1).factorization 2
  exact (Nat.add_comm a 1).trans v.symm

end OddUnitaryComponents


namespace UnitaryComponentSearch
open OddUnitaryComponents

def initial : State := ⟨2,1,3,1,0⟩

theorem witness_of_baseData {n k : ℕ}
    (b : BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2)) :
    Witness initial (n.factorization 2) (n.primeFactors.erase 2) n.factorization := by
  let U := n.primeFactors.erase 2
  let e := n.factorization
  have data (p) (hp : p ∈ U) := b.prime_data p hp
  refine ⟨by decide,by decide,b.exp_pos,by decide,
    (fun p hp => (data p hp).1),(fun p hp => (data p hp).2.1),
    (fun p hp => (data p hp).2.2),?_,(fun _ _ => Nat.coprime_one_right _),?_,?_⟩
  · intro p hp
    have pr := (data p hp).1
    have ne := (data p hp).2.1
    have h2 := pr.two_le
    calc
      initial.low ≤ p := by change 3 ≤ p; omega
      _ = p^1 := (pow_one _).symm
      _ ≤ p^(e p) := Nat.pow_le_pow_right pr.pos (data p hp).2.2
  · simpa only [initial,one_mul] using b.balance
  · simpa only [initial,zero_add] using b.valuation

end UnitaryComponentSearch

/- A fixed dyadic exponent absorbs its entire abundancy factor at every search node. -/

open Finset
namespace FixedDyadic
open UnitaryComponentSearch

structure Fraction where
  N : ℕ
  D : ℕ
deriving DecidableEq, Repr

def effective (s : State) (a : ℕ) : Fraction :=
  let u := s.den * (2^a+1)
  let v := s.num * 2^a
  let g := u.gcd v
  ⟨v/g,u/g⟩

def slots (s : State) (a : ℕ) : ℕ := a+1 - s.weight

def enough (z : Fraction) (t m : ℕ) : Prop := z.N*m^t ≤ z.D*(m+1)^t

instance (z : Fraction) (t m : ℕ) : Decidable (enough z t m) :=
  inferInstanceAs (Decidable (_ ≤ _))

structure Residual (z : Fraction) (s : State) (U : Finset ℕ) (e : ℕ → ℕ) : Prop where
  den_pos : 0 < z.D
  reduced : z.D.Coprime z.N
  balance : z.D*(∏ p ∈ U, (p^(e p)+1)) = z.N*(∏ p ∈ U, p^(e p))
  divides : z.D ∣ (∏ p ∈ U, p^(e p))
  odd : Odd z.D
  free : s.used.Coprime z.D
  forced : z.D.primeFactors ⊆ U

theorem residual {s a U e} (w : Witness s a U e) : Residual (effective s a) s U e := by
  let u := s.den*(2^a+1)
  let v := s.num*2^a
  let g := u.gcd v
  have hu : 0<u := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hd : 0<u/g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have cop : (u/g).Coprime (v/g) := Nat.coprime_div_gcd_div_gcd hg
  have bal : (u/g)*(∏ p ∈ U,(p^(e p)+1)) = (v/g)*(∏ p ∈ U,p^(e p)) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [Nat.mul_right_comm (u/g),Nat.mul_right_comm (v/g),
      Nat.div_mul_cancel (Nat.gcd_dvd_left u v),Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
    simpa only [u,v,Nat.mul_assoc] using w.balance
  have dv : u/g ∣ ∏ p ∈ U,p^(e p) :=
    cop.dvd_of_dvd_mul_left ⟨_,bal.symm⟩
  have odd : (2 : ℕ).Coprime (∏ p ∈ U,p^(e p)) :=
    Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_two_left.mpr ((w.prime p hp).odd_of_ne_two (w.odd p hp))).pow_right _
  have fr : s.used.Coprime (∏ p ∈ U,p^(e p)) :=
    Nat.Coprime.prod_right fun p hp => (w.free p hp).symm.pow_right _
  change Residual ⟨v/g,u/g⟩ s U e
  refine ⟨hd,cop,bal,dv,Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_right dv odd),
    Nat.Coprime.of_dvd_right dv fr,?_⟩
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have divides := (Nat.dvd_of_mem_primeFactors hp).trans dv
  obtain ⟨q,hq,hpow⟩ := (pr.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp divides
  exact ((Nat.prime_dvd_prime_iff_eq pr (w.prime q hq)).mp (pr.dvd_of_dvd_pow hpow)) ▸ hq

theorem slots_bound {s a U e} (w : Witness s a U e) : U.card ≤ slots s a := by
  have := w.weight_floor
  have := w.weight
  dsimp [slots]
  omega

theorem strict {s a U e} (w : Witness s a U e) (h : U.Nonempty) :
    (effective s a).D < (effective s a).N := by
  let z := effective s a
  have r := residual w
  have inc : (∏ p ∈ U,p^(e p)) < ∏ p ∈ U,(p^(e p)+1) :=
    Finset.prod_lt_prod_of_nonempty (fun _ hp => w.positive hp) (fun _ _ => Nat.lt_succ_self _) h
  have strong := Nat.mul_lt_mul_of_pos_left inc r.den_pos
  rw [r.balance] at strong
  exact Nat.lt_of_mul_lt_mul_right strong

theorem enough_of_lower {s a U e} (w : Witness s a U e) {m : ℕ}
    (lower : ∀ p ∈ U,m ≤ p^(e p)) : enough (effective s a) (slots s a) m := by
  let z := effective s a
  let k := U.card
  let t := slots s a
  have r := residual w
  have family := UnitaryComponentBounds.family_ratio U (fun _ => m) (fun p => p^(e p)) lower
  simp only [Finset.prod_const] at family
  have pos : 0 < ∏ p ∈ U,p^(e p) := Finset.prod_pos fun _ hp => w.positive hp
  have base : z.N*m^k ≤ z.D*(m+1)^k := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      z.N*m^k*(∏ p ∈ U,p^(e p)) = (z.N*(∏ p ∈ U,p^(e p)))*m^k := by ring
      _ = z.D*((∏ p ∈ U,(p^(e p)+1))*m^k) := by rw [← r.balance]; ring
      _ ≤ z.D*((m+1)^k * ∏ p ∈ U,p^(e p)) := Nat.mul_le_mul_left _ family
      _ = _ := by ring
  have steps : k ≤ t := slots_bound w
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le steps
  change z.N*m^t ≤ z.D*(m+1)^t
  rw [hb,pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul base (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem sole_component {s a U e} (w : Witness s a U e) {p : ℕ} (hp : p ∈ U)
    (cap : slots s a ≤ 1) : p^(e p) =
      (effective s a).D / ((effective s a).N - (effective s a).D) := by
  let z := effective s a
  have size := slots_bound w
  have eq : U = {p} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hp)
    (by simpa only [Finset.card_singleton] using size.trans cap)).symm
  have bal := (residual w).balance
  have lt := strict w ⟨p,hp⟩
  change z.D < z.N at lt
  rw [eq] at bal
  simp only [Finset.prod_singleton] at bal
  change z.D*(p^(e p)+1) = z.N*p^(e p) at bal
  have factor : (z.N-z.D)*p^(e p) = z.D := by
    have alt : z.D*(p^(e p)+1) = ((z.N-z.D)+z.D)*p^(e p) := by
      rw [Nat.sub_add_cancel lt.le]; exact bal
    nlinarith only [alt]
  change p^(e p) = z.D/(z.N-z.D)
  calc
    _ = ((z.N-z.D)*p^(e p))/(z.N-z.D) := (Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt lt)).symm
    _ = z.D/(z.N-z.D) := congrArg (·/(z.N-z.D)) factor

end FixedDyadic

open Finset
namespace FixedDyadic
open UnitaryComponentSearch

def recognized (n : ℕ) : Prop := n=6 ∨ n=60 ∨ n=90 ∨ n=87360

instance (n : ℕ) : Decidable (recognized n) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def value (a : ℕ) (s : State) (U : Finset ℕ) (e : ℕ → ℕ) : ℕ :=
  2^a * (s.used * ∏ p ∈ U, p^(e p))

theorem settled {s a U e} (w : Witness s a U e)
    (same : (effective s a).N = (effective s a).D)
    (known : recognized (2^a*s.used)) : recognized (value a s U e) := by
  have empty : U = ∅ := by
    by_contra ne
    have h := strict w (Finset.nonempty_iff_ne_empty.mpr ne)
    omega
  simpa only [value,empty,Finset.prod_empty,mul_one] using known

def impossible (s : State) (a : ℕ) : Prop :=
  let z := effective s a
  let t := slots s a
  z.N < z.D ∨ z.D%2≠1 ∨ ¬ s.used.Coprime z.D ∨ t=0 ∨ t < z.D.primeFactors.card ∨ ¬ enough z t s.low

instance (s : State) (a : ℕ) : Decidable (impossible s a) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

theorem possible {s a U e} (w : Witness s a U e) (nonempty : U.Nonempty) : ¬ impossible s a := by
  rintro (lt | even | clash | zero | many | deficit)
  · exact (Nat.not_lt_of_ge (strict w nonempty).le) lt
  · exact even (Nat.odd_iff.mp (residual w).odd)
  · exact clash (residual w).free
  · have pos := Finset.card_pos.mpr nonempty
    have floor := slots_bound w
    omega
  · exact (Nat.not_lt_of_ge ((Finset.card_le_card (residual w).forced).trans (slots_bound w))) many
  · exact deficit (enough_of_lower w w.lower)

def grow (z : Fraction) (t : ℕ) : ℕ → ℕ → ℕ
  | 0,r => r
  | f+1,r => if enough z t r then grow z t f (2*r) else r

def bisect (z : Fraction) (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | f+1,l,r =>
    if r≤l+1 then l else
      let m := (l+r)/2
      if enough z t m then bisect z t f m r else bisect z t f l m

def cutoff (z : Fraction) (t low : ℕ) : ℕ :=
  bisect z t 70 low (grow z t 64 (low+1))

def good (s : State) (x : ℕ) : Bool :=
  decide (s.low ≤ x ∧ x%2=1 ∧ x.Coprime s.used ∧ x.primeFactors.card=1)

theorem good_pow {s a U e} (w : Witness s a U e) {p : ℕ} (hp : p ∈ U) :
    good s (p^(e p)) = true := by
  apply decide_eq_true
  exact ⟨w.lower p hp,Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),
    (w.free p hp).pow_left _,
    isPrimePow_iff_card_primeFactors_eq_one.mp ⟨p,e p,(w.prime p hp).prime,w.exponent p hp,rfl⟩⟩

def visits (C : Finset ℕ) (s : State) (child : ℕ → Bool) : Bool :=
  @decide (∀ x ∈ C, good s x = true → child x = true)
    (Finset.decidableDforallFinset (s := C) (p := fun x _ => good s x = true → child x = true))

theorem visits_true {C s child} (h : visits C s child = true) :
    ∀ x ∈ C, good s x = true → child x = true :=
  @of_decide_eq_true _ (Finset.decidableDforallFinset (s := C)
    (p := fun x _ => good s x = true → child x = true)) h

def row (s : State) (a : ℕ) (child : ℕ → Bool) : Bool :=
  let z := effective s a
  let t := slots s a
  if t ≤ 1 then visits {z.D/(z.N-z.D)} s child else
    let cut := cutoff z t s.low
    decide (¬ enough z t (cut+1)) && visits (Finset.Icc s.low cut) s child

theorem row_covers {s a U e child} (w : Witness s a U e) (closed : row s a child = true)
    {p : ℕ} (hp : p ∈ U) (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : child (p^(e p))=true := by
  let z := effective s a
  let t := slots s a
  let cut := cutoff z t s.low
  have gate := good_pow w hp
  by_cases tiny : slots s a ≤ 1
  · simp only [row,if_pos tiny] at closed
    apply visits_true closed _ _ gate
    exact Finset.mem_singleton.mpr (sole_component w hp tiny)
  · simp only [row,if_neg tiny] at closed
    obtain ⟨outside,tested⟩ := Bool.and_eq_true_iff.mp closed
    have stop := of_decide_eq_true outside
    have upper : p^(e p) ≤ cut := by
      by_contra! larger
      exact stop (enough_of_lower w (fun q hq => (Nat.succ_le_of_lt larger).trans (least q hq)))
    exact visits_true tested _ (Finset.mem_Icc.mpr ⟨w.lower p hp,upper⟩) gate

def check : ℕ → ℕ → State → Bool
  | 0,a,s => decide ((effective s a).N=(effective s a).D ∧ recognized (2^a*s.used))
  | fuel+1,a,s =>
    if (effective s a).N=(effective s a).D then decide (recognized (2^a*s.used))
    else if impossible s a then true
    else row s a fun x => check fuel a (s.next x)

theorem check_sound {fuel a s U e} (w : Witness s a U e) (ok : check fuel a s = true) :
    recognized (value a s U e) := by
  induction fuel generalizing s U with
  | zero =>
    obtain ⟨same,known⟩ := of_decide_eq_true ok
    exact settled w same known
  | succ fuel ih =>
    simp only [check] at ok
    split at ok
    next same => exact settled w same (of_decide_eq_true ok)
    next unequal =>
      have nonempty : U.Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro empty
        have h := (residual w).balance
        rw [empty] at h
        simp only [Finset.prod_empty,mul_one] at h
        exact unequal h.symm
      split at ok
      next fail => exact ((possible w nonempty) fail).elim
      next =>
        obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) nonempty
        have accept := row_covers w ok hp least
        have next := w.next_of_min hp least
        have known := ih next accept
        have eq := Finset.mul_prod_erase U (fun q => q^(e q)) hp
        change recognized (2^a * (s.used * p^(e p) * ∏ q ∈ U.erase p, q^(e q))) at known
        simpa only [value,Nat.mul_assoc,eq] using known

end FixedDyadic

open Finset
namespace FixedDyadic
open UnitaryComponentSearch OddUnitaryComponents

theorem at_least_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ≤ n.primeFactors.card := by
  have balance := upy_formula n hn
  by_contra! small
  by_cases empty : n.primeFactors.card=0
  · rw [Finset.card_eq_zero.mp empty] at balance
    simp only [Finset.prod_empty] at balance
    omega
  · have single : n.primeFactors.card=1 := by omega
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp single
    have ordinary := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    rw [hp] at balance ordinary
    simp only [Finset.prod_singleton] at balance ordinary
    have one : n=1 := by omega
    simp [one] at single

theorem classified_of_check {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (checked : check (n.factorization 2+2) (n.factorization 2) initial = true) : recognized n := by
  let k := n.primeFactors.card-1
  have floor := at_least_two hn
  have hk : 0 < k := by dsimp [k]; omega
  have card : n.primeFactors.card=k+1 := by dsimp [k]; omega
  have b := bases_of_balance hn.2.ne' hk card (upy_formula n hn)
  have answer := check_sound (witness_of_baseData b) checked
  have eq : value (n.factorization 2) initial (n.primeFactors.erase 2) n.factorization = n := by
    simpa only [value,initial,one_mul] using b.ordinary.symm
  exact eq ▸ answer

end FixedDyadic

open FixedDyadic UnitaryComponentSearch

namespace FixedDyadic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a1 : check 3 1 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a2 : check 4 2 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a3 : check 5 3 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a4 : check 6 4 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a5 : check 7 5 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a6 : check 8 6 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a7 : check 9 7 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a8 : check 10 8 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a9 : check 11 9 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a10 : check 12 10 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a11 : check 13 11 initial = true := by decide +kernel


theorem classify_eleven (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 ≤ 11) : n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  have card := at_least_two hn
  have pos := (OddUnitaryComponents.bases_of_balance (k := n.primeFactors.card-1) hn.2.ne' (by omega) (by omega)
    (OddUnitaryComponents.upy_formula n hn)).exp_pos
  apply classified_of_check hn
  generalize n.factorization 2 = a at ha pos ⊢
  interval_cases a <;> first
    | exact check_a1
    | exact check_a2
    | exact check_a3
    | exact check_a4
    | exact check_a5
    | exact check_a6
    | exact check_a7
    | exact check_a8
    | exact check_a9
    | exact check_a10
    | exact check_a11

end FixedDyadic
end

section
/- Closed fixed-exponent search at 13. -/
namespace FixedDyadic
open UnitaryComponentSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check_a13 : check 15 13 initial=true := by decide +kernel
end FixedDyadic
end

section
/- A residual equation for an increasing list of distinct prime-power components. -/
namespace OMA.ComponentSearch

/-- P/Q is the abundancy required of the remaining components. -/
structure Tail (k lo P Q : ℕ) (used xs : List ℕ) : Prop where
  ordered : xs.Pairwise (· < ·)
  length_eq : xs.length = k
  floor : ∀ x ∈ xs, lo ≤ x
  powers : ∀ x ∈ xs, IsPrimePow x
  distinct : (used ++ xs.map Nat.minFac).Nodup
  two : 2 ∈ used ++ xs.map Nat.minFac
  balance : Q * (xs.map (·+1)).prod = P * xs.prod

theorem tail_step {k lo P Q x : ℕ} {used xs : List ℕ}
    (h : Tail (k+1) lo P Q used (x::xs)) {P' Q' g : ℕ}
    (hg : 0 < g) (hp : P*x = P'*g) (hq : Q*(x+1) = Q'*g) :
    Tail k (x+1) P' Q' (used ++ [x.minFac]) xs := by
  have ho := List.pairwise_cons.mp h.ordered
  refine ⟨ho.2, by simpa using h.length_eq, fun y hy => ho.1 y hy,
    fun y hy => h.powers y (List.mem_cons_of_mem _ hy), ?_, ?_, ?_⟩
  · simpa using h.distinct
  · simpa using h.two
  · have hb := h.balance
    simp only [List.map_cons,List.prod_cons,← Nat.mul_assoc,hp,hq] at hb
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa only [Nat.mul_left_comm, Nat.mul_assoc,
      Nat.mul_comm] using hb)

theorem upperRatio (xs : List ℕ) (m : ℕ) (h : ∀ x ∈ xs, m ≤ x) :
    (xs.map (·+1)).prod * m ^ xs.length ≤ xs.prod * (m+1)^xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have h1 : (y+1)*m ≤ y*(m+1) := by nlinarith [h y (by simp)]
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
    simpa only [List.map_cons, List.prod_cons, List.length_cons, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul h1 h2

theorem cutoff {k lo P Q x U : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs))
    (hcut : Q * (U+1)^k < P * U^k) : x < U := by
  by_contra! hh
  have hx : ∀ y ∈ x::xs, U ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ht
    · exact hh
    · exact hh.trans (List.pairwise_cons.mp h.ordered |>.1 y ht).le
  have hbound := Nat.mul_le_mul_left Q (upperRatio (x::xs) U hx)
  rw [h.length_eq, ← Nat.mul_assoc, h.balance] at hbound
  have hpos : 0 < (x::xs).prod := List.prod_pos fun y hy => (h.powers y hy).one_lt.trans_le' (by decide)
  have := Nat.mul_lt_mul_of_pos_right hcut hpos
  simp only [mul_assoc, mul_left_comm, mul_comm] at hbound this
  omega

end OMA.ComponentSearch

namespace OMA.ComponentSearch

theorem strict_gain (x : ℕ) (xs : List ℕ) : (x::xs).prod < ((x::xs).map (·+1)).prod := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    change x*(y::ys).prod < (x+1)*((y::ys).map (·+1)).prod
    have h := ih y
    nlinarith only [Nat.mul_le_mul_left x h.le, h, Nat.zero_le (y::ys).prod]

theorem below_target {k lo P Q x : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hq : 0 < Q) : Q < P := by
  have hh := Nat.mul_lt_mul_of_pos_left (strict_gain x xs) hq
  rw [h.balance] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem next_primepow {k lo P Q x : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) : IsPrimePow x ∧ lo ≤ x ∧ x.minFac ∉ used := by
  refine ⟨h.powers x List.mem_cons_self,h.floor x List.mem_cons_self,?_⟩
  have hd := List.pairwise_append.mp h.distinct
  exact fun hin => hd.2.2 _ hin _ List.mem_cons_self rfl

/-- A computable conservative endpoint; a verified multiplication detects any unfinished bound. -/
def upper (k P Q : ℕ) := k*P/(P-Q)+1

end OMA.ComponentSearch
end

section
/- Necessary conditions for completions of a unitary-perfect component prefix. -/
namespace OMA.ComponentSearch

open Finset

/-- P/Q is the reduced quotient of the missing abundancy. -/
def Completes (P Q : ℕ) (L : List ℕ) : Prop := P * L.prod = Q * (L.map (·+1)).prod

def bases (L : List ℕ) : Finset ℕ := (L.map Nat.minFac).toFinset

def required (Q : ℕ) (needsTwo : Bool) : Finset ℕ :=
  if needsTwo then insert 2 Q.primeFactors else Q.primeFactors

theorem base_of_dvd_component {p x : ℕ} (hp : p.Prime) (hx : IsPrimePow x) (hd : p ∣ x) :
    x.minFac = p := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hx
  rw [hq.pow_minFac hk.ne']
  exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm

theorem base_of_dvd_prod {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hx : ∀ x ∈ L, IsPrimePow x) (hd : p ∣ L.prod) : p ∈ bases L := by
  induction L with
  | nil => simp [hp.not_dvd_one] at hd
  | cons x L ih =>
    rcases hp.dvd_mul.mp hd with hd | hd
    · simp [bases,base_of_dvd_component hp (hx _ (by simp)) hd]
    · have := ih (fun y hy => hx _ (by simp [hy])) hd
      simpa [bases] using Or.inr (a := p = x.minFac) this

theorem required_subset {P Q : ℕ} {L : List ℕ} {needsTwo : Bool}
    (hc : Q.Coprime P) (h : Completes P Q L) (hL : ∀ x ∈ L, IsPrimePow x)
    (h2 : needsTwo = true → 2 ∈ bases L) : required Q needsTwo ⊆ bases L := by
  have hd : Q ∣ L.prod := hc.dvd_of_dvd_mul_left (h ▸ dvd_mul_right Q _)
  have hs : Q.primeFactors ⊆ bases L := fun p hp =>
    base_of_dvd_prod (Nat.prime_of_mem_primeFactors hp) hL ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  cases needsTwo
  · exact hs
  · exact insert_subset (h2 rfl) hs

theorem required_card_le {F : Finset ℕ} {L : List ℕ} (h : F ⊆ bases L) : F.card ≤ L.length := by
  exact (card_le_card h).trans (by simpa [bases] using (L.map Nat.minFac).toFinset_card_le)

theorem forced_of_full {F : Finset ℕ} {L : List ℕ} {x : ℕ}
    (hF : F ⊆ bases (x::L)) (hcard : (x::L).length ≤ F.card) : x.minFac ∈ F := by
  have hEq : F = bases (x::L) := eq_of_subset_of_card_le hF (by
    apply le_trans _ hcard
    simpa [bases] using ((x::L).map Nat.minFac).toFinset_card_le)
  simp [hEq,bases]

theorem disjoint_old {F : Finset ℕ} {used L : List ℕ}
    (hF : F ⊆ bases L) (hn : (used ++ L.map Nat.minFac).Nodup) :
    ∀ p ∈ F, p ∉ used := by
  intro p hp hu
  exact List.disjoint_of_nodup_append hn hu (List.mem_toFinset.mp (hF hp))

theorem forced_or_smooth {P Q x : ℕ} {L : List ℕ} {F : Finset ℕ}
    (h : Completes P Q (x::L)) (hp : ∀ y ∈ L, IsPrimePow y) (hP : P ≠ 0)
    (hF : F ⊆ bases (x::L)) (ht : L.length ≤ F.card) :
    x.minFac ∈ F ∨ (∀ r, r.Prime → r ∣ x+1 → r ∈ P.primeFactors ∪ F) ∧
      (∀ r, r.Prime → r ∉ F → ∀ e : ℕ, r ^ e ∣ x+1 → r ^ e ∣ P) := by
  by_cases hx : x.minFac ∈ F
  · exact Or.inl hx
  right
  have sub : F ⊆ bases L := by
    intro q hq
    have := hF hq
    simp only [bases,List.map_cons,List.toFinset_cons,mem_insert] at this
    exact this.resolve_left (fun e => hx (e ▸ hq))
  have heq : F = bases L := eq_of_subset_of_card_le sub (by
    apply le_trans _ ht
    simpa [bases] using (L.map Nat.minFac).toFinset_card_le)
  have hprod : x+1 ∣ x * (P*L.prod) := by
    calc x+1 ∣ Q * ((x+1) * (L.map (·+1)).prod) := dvd_mul_of_dvd_right (dvd_mul_right _ _) Q
         _ = x * (P*L.prod) := by simpa [Completes,mul_left_comm] using h.symm
  have htail := (show (x+1).Coprime x by simp).dvd_of_dvd_mul_left hprod
  constructor
  · intro r hr hd
    rcases hr.dvd_mul.mp (hd.trans htail) with hP' | hL'
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hr,hP',hP⟩)
    · exact mem_union_right _ (heq ▸ base_of_dvd_prod hr hp hL')
  · intro r hr hnot e hd
    have hnd : ¬ r ∣ L.prod := fun he => hnot (heq ▸ base_of_dvd_prod hr hp he)
    exact ((hr.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_right (hd.trans htail)

end OMA.ComponentSearch
end

section
/- Bounded generators for candidate prime powers and integers supported on a given list. -/
namespace OMA.UnitarySearch

/-- Powers of p in [lo,hi], including its zeroth power where applicable. -/
def powers (p lo hi : ℕ) : List ℕ :=
  ((List.range (Nat.log p hi + 1)).map (p ^ ·)).filter (lo ≤ ·)

theorem powers_complete {p lo hi e : ℕ} (hp : 1 < p) (hl : lo ≤ p^e) (hu : p^e ≤ hi) :
    p^e ∈ powers p lo hi := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨e, List.mem_range.mpr ?_, rfl⟩, by simpa⟩
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hu)

def smooth : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (powers p 1 hi).flatMap fun u =>
      (smooth ps (hi / u)).map (u * ·)

/-- Every positive integer with the given prime support and size occurs in the list.
The list can contain extraneous candidates if F includes composite numbers. -/
theorem smooth_complete {F : List ℕ} {x hi : ℕ} (hx : 0 < x) (hu : x ≤ hi)
    (hs : ∀ p, p.Prime → p ∣ x → p ∈ F) : x ∈ smooth F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smooth,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans (Nat.ordCompl_dvd x p))) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ powers p 1 hi := by
        by_cases hp : p.Prime
        · exact powers_complete hp.one_lt hu1 hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          simp [powers,u,he]
          exact ⟨0, Nat.zero_le _, Or.inr rfl⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup,huv⟩⟩
      exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)

end OMA.UnitarySearch
end

section
namespace OMA.ComponentSearch

open OMA.UnitarySearch

def candidates (k lo hi P : ℕ) (F hints : List ℕ) : List ℕ :=
  let powersOf := F.flatMap fun p => powers p lo hi
  if k ≤ F.length then powersOf
  else if k ≤ F.length+1 then powersOf ++
    ((smooth (F ++ hints.filter (fun p => p ∣ P ∧ p ∉ F)) (hi+1)).map (·-1)).filter (lo ≤ ·)
  else List.range' lo (hi+1-lo)

theorem candidates_complete {k lo hi P Q x : ℕ} {F hints used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup)
    (hsub : F.toFinset ⊆ bases (x::xs))
    (hP : P ≠ 0) (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints)
    (hu : x ≤ hi) : x ∈ candidates k lo hi P F hints := by
  have hlen : F.toFinset.card = F.length := List.toFinset_card_of_nodup hf
  have hx := h.powers x List.mem_cons_self
  have hlo := h.floor x List.mem_cons_self
  have hpow (hm : x.minFac ∈ F.toFinset) : x ∈ F.flatMap (fun p => powers p lo hi) := by
    obtain ⟨p,e,hp,he,hh⟩ := (isPrimePow_nat_iff x).mp hx
    subst x
    rw [hp.pow_minFac he.ne'] at hm
    exact List.mem_flatMap.mpr ⟨p,List.mem_toFinset.mp hm,powers_complete hp.one_lt hlo hu⟩
  unfold candidates
  split
  · exact hpow (forced_of_full hsub (by rw [h.length_eq, hlen]; assumption))
  split
  · rcases forced_or_smooth h.balance.symm (fun y hy => h.powers y (List.mem_cons_of_mem _ hy))
      hP hsub (by have := h.length_eq; simp at this; omega) with hm | ⟨hs,_⟩
    · exact List.mem_append_left _ (hpow hm)
    · apply List.mem_append_right
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨x+1, smooth_complete (by omega) (by omega) ?_,by simp⟩, by simpa⟩
      intro r hr hd
      by_cases hrF : r ∈ F
      · simp [hrF]
      · have hprime := (Finset.mem_union.mp (hs r hr hd)).resolve_right (by simpa using hrF)
        have hdP := Nat.dvd_of_mem_primeFactors hprime
        simp [hp r hr hdP,hdP,hrF]
  · simp only [List.mem_range'_1]; exact ⟨hlo, by omega⟩

end OMA.ComponentSearch
end

section
namespace OMA.ComponentSearch

open Finset

/-- An upper bound for the remaining abundancy, cross-multiplied to stay in Nat.
Every required base consumes one distinct slot whose component is at least w p. -/
theorem weightedRatio {lo : ℕ} (w : ℕ → ℕ) (L : List ℕ) (F : Finset ℕ)
    (hF : F ⊆ bases L) (hn : (L.map Nat.minFac).Nodup)
    (hlo : ∀ x ∈ L, lo ≤ x) (hw : ∀ x ∈ L, x.minFac ∈ F → w x.minFac ≤ x) :
    (L.map (·+1)).prod * lo^(L.length - F.card) * (∏ p ∈ F, w p) ≤
      L.prod * (lo+1)^(L.length - F.card) * (∏ p ∈ F, (w p + 1)) := by
  induction L generalizing F with
  | nil =>
    have : F = ∅ := by simpa [bases] using hF
    simp [this]
  | cons x L ih =>
    have hn' := List.nodup_cons.mp hn
    have hlow : ∀ y ∈ L, lo ≤ y := fun y hy => hlo y (List.mem_cons_of_mem x hy)
    have hsub : F.erase x.minFac ⊆ bases L := by
      intro p hp
      obtain ⟨hpne,hpm⟩ := mem_erase.mp hp
      have hm := hF hpm
      simpa [bases,hpne] using hm
    by_cases hx : x.minFac ∈ F
    · have hs : (x+1)*w x.minFac ≤ x*(w x.minFac+1) := by nlinarith [hw x (by simp) hx]
      have hi := ih (F.erase x.minFac) hsub hn'.2 hlow
        (fun y hy hm => hw y (List.mem_cons_of_mem x hy) (mem_of_mem_erase hm))
      have hc : (x::L).length - F.card = L.length - (F.erase x.minFac).card := by
        have := card_erase_add_one hx
        simp only [List.length_cons]
        omega
      rw [hc, ← mul_prod_erase F w hx, ← mul_prod_erase F (fun p => w p + 1) hx]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul hs hi
    · have hsub' : F ⊆ bases L := by simpa [erase_eq_of_notMem hx] using hsub
      have hs : (x+1)*lo ≤ x*(lo+1) := by nlinarith [hlo x (by simp)]
      have hi := ih F hsub' hn'.2 hlow (fun y hy hm => hw y (List.mem_cons_of_mem x hy) hm)
      have hc : (x::L).length - F.card = L.length - F.card + 1 := by
        have := required_card_le hsub'
        simp only [List.length_cons]
        omega
      rw [hc, pow_succ, pow_succ]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul hs hi

theorem Tail.forced_bound {k lo P Q : ℕ} {used L : List ℕ} (h : Tail k lo P Q used L)
    (F : Finset ℕ) (w : ℕ → ℕ) (hF : F ⊆ bases L)
    (hw : ∀ x ∈ L, x.minFac ∈ F → w x.minFac ≤ x) :
    P * lo^(k - F.card) * (∏ p ∈ F, w p) ≤
      Q * (lo+1)^(k - F.card) * (∏ p ∈ F, (w p + 1)) := by
  have hi := weightedRatio w L F hF (List.nodup_append.mp h.distinct).2.1 h.floor hw
  have hm := Nat.mul_le_mul_left Q hi
  rw [← mul_assoc, ← mul_assoc, h.balance, h.length_eq] at hm
  have hpos : 0 < L.prod := List.prod_pos fun y hy => (h.powers y hy).one_lt.trans_le' (by decide)
  exact Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hm) hpos

theorem Tail.force_subset {k lo P Q : ℕ} {used L : List ℕ} (h : Tail k lo P Q used L)
    (hc : Q.Coprime P) : required Q (decide (2 ∉ used)) ⊆ bases L := by
  apply required_subset hc h.balance.symm h.powers
  intro h2
  have hu : 2 ∉ used := of_decide_eq_true h2
  simpa [bases] using (List.mem_append.mp h.two).resolve_left hu

/-- A known prime-power divisor of the entire remaining product must be absorbed by the
unique component with that prime base. -/
theorem power_dvd_component {p e x : ℕ} (hp : p.Prime) (L : List ℕ)
    (hx : x ∈ L) (hbase : x.minFac = p) (hpow : ∀ y ∈ L, IsPrimePow y)
    (hn : (L.map Nat.minFac).Nodup) (hd : p^e ∣ L.prod) : p^e ∣ x := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    have hn' := List.nodup_cons.mp hn
    have hs : ∀ z ∈ ys, IsPrimePow z := fun z hz => hpow z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.mp hx with rfl | hx
    · have hnd : ¬ p ∣ ys.prod := by
        intro hc
        exact hn'.1 (hbase ▸ List.mem_toFinset.mp (base_of_dvd_prod hp hs hc))
      exact ((hp.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_right hd
    · have hnd : ¬ p ∣ y := by
        intro hc
        have hy := base_of_dvd_component hp (hpow y (by simp)) hc
        exact hn'.1 (List.mem_map.mpr ⟨x,hx,hbase.trans hy.symm⟩)
      exact ih hx hs hn'.2 (((hp.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_left hd)

/-- Two checkable sufficient conditions for using p^e as a lower bound on its component. -/
theorem Tail.lower_power {k lo P Q p e : ℕ} {used L : List ℕ}
    (h : Tail k lo P Q used L) (hc : Q.Coprime P) (hp : p.Prime)
    (cert : p^e ∣ Q ∨ p^(e-1) < lo) {x : ℕ} (hx : x ∈ L) (hb : x.minFac = p) :
    p^e ≤ x := by
  have hxp := h.powers x hx
  rcases cert with hd | hs
  · have hprod : Q ∣ L.prod := hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
    exact Nat.le_of_dvd (by have := hxp.one_lt; omega)
      (power_dvd_component hp L hx hb h.powers (List.nodup_append.mp h.distinct).2.1 (hd.trans hprod))
  · obtain ⟨q,j,hq,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hxp
    rw [hq.pow_minFac hj.ne'] at hb
    subst q
    have hv := h.floor _ hx
    apply Nat.pow_le_pow_right hp.pos
    by_contra! hh
    have := Nat.pow_le_pow_right hp.pos (show j ≤ e-1 by omega)
    omega

end OMA.ComponentSearch
end

section
/- Exact rational upper bounds for the abundancy of a residual list. -/

namespace OMA.ComponentSearch

/-- Smallest prime power at least U and divisible by the entire p-part of Q.
For p=2 the search can also supply a known lower bound on the two-component. -/
def firstForcedPower (U Q minTwo p : ℕ) :=
  p ^ max (padicValNat p Q) (Nat.clog p (max U (if p = 2 then minTwo else 0)))

/-- Returns true if a suffix with all its values ≥ U has too little abundancy.
F lists the mandatory prime bases; repeats in F are ignored. -/
def impossibleAt (k U P Q : ℕ) (F : List ℕ) (minTwo : ℕ := 0) : Bool :=
  let S := F.toFinset
  let w := firstForcedPower U Q minTwo
  decide (Q * (U+1)^(k-S.card) * (∏ p ∈ S, (w p+1)) <
    P * U^(k-S.card) * (∏ p ∈ S, w p))

theorem impossibleAt_false_of_tail {k lo P Q U : ℕ} {used L F : List ℕ}
    (h : Tail k lo P Q used L) (hc : Q.Coprime P) (hF : F.toFinset ⊆ bases L)
    (hu : ∀ x ∈ L, U ≤ x) (minTwo : ℕ)
    (h2 : ∀ x ∈ L, x.minFac = 2 → minTwo ≤ x) :
    impossibleAt k U P Q F minTwo = false := by
  let h' : Tail k U P Q used L := { h with floor := hu }
  have hw (x : ℕ) (hx : x ∈ L) (_ : x.minFac ∈ F.toFinset) :
      firstForcedPower U Q minTwo x.minFac ≤ x := by
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff x).mp (h.powers x hx)
    have hbase := hp.pow_minFac he.ne'
    have hdiv := h'.lower_power hc hp (e := padicValNat p Q) (.inl pow_padicValNat_dvd) hx hbase
    rw [hbase,firstForcedPower]
    apply Nat.pow_le_pow_right hp.pos
    apply max_le
    · exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hdiv
    · apply Nat.clog_le_of_le_pow
      apply max_le (hu _ hx)
      by_cases htwo : p = 2
      · simpa only [if_pos htwo] using h2 _ hx (hbase.trans htwo)
      · simp [htwo]
  have H := h'.forced_bound F.toFinset (firstForcedPower U Q minTwo) hF hw
  simpa only [impossibleAt, decide_eq_false_iff_not, not_lt] using H

theorem impossibleAt_cutoff {k lo P Q U x : ℕ} {used xs F : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hc : Q.Coprime P)
    (hF : F.toFinset ⊆ bases (x::xs)) (hcut : impossibleAt k U P Q F = true) : x < U := by
  by_contra! hh
  have hu : ∀ y ∈ x::xs, U ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact hh
    · exact hh.trans ((List.pairwise_cons.mp h.ordered).1 _ hm).le
  have H := impossibleAt_false_of_tail h hc hF hu 0 (by simp)
  simp [hcut] at H

end OMA.ComponentSearch
end

section
/- Exact equations for the final one or two strictly increasing components. -/

namespace OMA.UnitaryEndpoints

theorem one_remaining {A B x : ℕ} (hAB : A < B) (h : A * (x+1) = B*x) :
    (B-A) ∣ A ∧ x = A / (B-A) := by
  have he := Nat.sub_add_cancel hAB.le
  have hx : A = (B-A)*x := by nlinarith only [congrArg (· * x) he, h]
  refine ⟨⟨x,hx⟩, ?_⟩
  conv_rhs => lhs; rw [hx]
  rw [Nat.mul_div_cancel_left _ (by omega)]


end OMA.UnitaryEndpoints
end

section
/- A prime divisor of a reduced missing denominator lies in one of the two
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
end

section
namespace OMA.ComponentSearch

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then hi else
      let mid := (lo+hi)/2
      if test mid then bisect test fuel lo mid else bisect test fuel mid hi

def endBound (k lo P Q : ℕ) (F : List ℕ) (minTwo : ℕ) :=
  let hi := upper k P Q + 1
  bisect (fun x => impossibleAt k x P Q F minTwo) (Nat.log2 hi+1) lo hi


end OMA.ComponentSearch
end

section
/- Certifying prefix splits lets disjoint search subtrees be checked independently. -/
namespace OMA.ComponentSearch

def usable (minTwo lo : ℕ) (used : List ℕ) (x : ℕ) : Bool :=
  decide (lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x))


end OMA.ComponentSearch
end

section
/- A prime-power component can be tested with one integer logarithm. -/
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
end

section
/- Powers of two consumed by the successor of each remaining odd component. -/
namespace OMA.ComponentSearch

theorem odd_product {xs : List ℕ} (ho : ∀ x ∈ xs, ¬ 2 ∣ x) : ¬ 2 ∣ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons,Nat.prime_two.dvd_mul]
    exact fun hh => hh.elim (ho x (by simp)) (ih (fun y hy => ho y (by simp [hy])))

theorem successor_budget {xs : List ℕ} (ho : ∀ x ∈ xs, ¬ 2 ∣ x) :
    2^xs.length ∣ (xs.map (·+1)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hhx := ho x (by simp)
    have hd : 2 ∣ x+1 := by omega
    simpa only [List.length_cons,pow_succ',List.map_cons,List.prod_cons] using
      Nat.mul_dvd_mul hd (ih fun y hy => ho y (by simp [hy]))

theorem tail_budget_valuation {k lo P Q : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P ≠ 0) (hq : Q ≠ 0) :
    padicValNat 2 Q + padicValNat 2 (xs.map (·+1)).prod =
      padicValNat 2 P + padicValNat 2 xs.prod := by
  have hxp : 0 < xs.prod := List.prod_pos fun x hx => (h.powers x hx).one_lt.trans' (by decide)
  have hsp : 0 < (xs.map (·+1)).prod := List.prod_pos <| by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    omega
  simpa only [padicValNat.mul hq hsp.ne',padicValNat.mul hp hxp.ne'] using
    congrArg (padicValNat 2) h.balance

theorem two_already_used {k lo P Q : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hused : 2 ∈ used) : 2^k ∣ P := by
  have oddList (x : ℕ) (hx : x ∈ xs) (he : 2 ∣ x) : False := by
    have hmin := (Nat.minFac_eq_two_iff x).mpr he
    exact (List.nodup_append.mp h.distinct).2.2 2 hused 2
      (List.mem_map.mpr ⟨x,hx,hmin⟩) rfl
  have hz : (2^k).Coprime xs.prod :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (odd_product oddList)).pow_left k
  refine hz.dvd_of_dvd_mul_right ?_
  rw [← h.balance,← h.length_eq]
  exact dvd_mul_of_dvd_right (successor_budget oddList) _


end OMA.ComponentSearch
end

section
/- Necessary arithmetic tests once the even component is already assigned. -/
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
end

section
/- Candidate generation for odd suffixes from previously verified prime bases. -/
namespace OMA.ComponentSearch

def evenChoices (guess k lo P Q : ℕ) (F used : List ℕ) : Option (List ℕ) :=
  if k=1 then some [Q/(P-Q)]
  else if k=2 then twoKnown P Q F
  else
    let u := if guess=0 then endBound k lo P Q F 0 else guess
    if impossibleAt k u P Q F 0 then some (candidates k lo (u-1) P F used)
    else none

theorem evenChoices_complete {guess k lo P Q x : ℕ} {F used xs values : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup) (hpr : primeList F)
    (hsub : F.toFinset ⊆ bases (x::xs)) (hc : Q.Coprime P) (hQ : 0 < Q)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ used)
    (hout : evenChoices guess k lo P Q F used = some values) : x ∈ values := by
  have hlt := below_target h hQ
  have hl := h.length_eq
  unfold evenChoices at hout
  split at hout
  next h1 =>
    have hn : xs=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    subst xs
    have he := (OMA.UnitaryEndpoints.one_remaining hlt (show Q*(x+1)=P*x by simpa using h.balance)).2
    simp [← Option.some.inj hout,he]
  next h1 =>
    split at hout
    next h2 =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        have hn : ys=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        subst ys
        apply twoKnown_complete hQ hlt hc.symm (h.powers _ (by simp)) (h.powers _ (by simp))
          (List.pairwise_cons.mp h.ordered |>.1 y (by simp)) _ hpr hout
        simpa [mul_assoc] using h.balance
    next h2 =>
      let u := if guess=0 then endBound k lo P Q F 0 else guess
      change (if impossibleAt k u P Q F 0 then some (candidates k lo (u-1) P F used) else none) = some values at hout
      split at hout
      next hh =>
        rw [← Option.some.inj hout]
        apply candidates_complete h hf hsub (by omega) hp
        suffices x < u by omega
        by_contra! hxu
        have hu : ∀ y ∈ x::xs, u ≤ y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | ht
          · exact hxu
          · exact hxu.trans ((List.pairwise_cons.mp h.ordered).1 y ht).le
        have := impossibleAt_false_of_tail h hc hsub hu 0 (by simp)
        simp [hh] at this
      next => contradiction

end OMA.ComponentSearch
end

section
/- Powers of an odd prime consume at most the two-adic capacity of the prime's successor. -/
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
end

section
/- A fixed number of optional odd bases must supply the outstanding two-adic valuation. -/
namespace OMA.ComponentSearch
open Finset

def succCost (x : ℕ) := padicValNat 2 (x+1)
def baseCost (p : ℕ) := if p = 2 then 0 else succCost p

theorem succCost_le_baseCost {x : ℕ} (hx : IsPrimePow x) : succCost x ≤ baseCost x.minFac := by
  by_cases h : x.minFac = 2
  · have hd := (Nat.minFac_eq_two_iff x).mp h
    have hodd : ¬ 2 ∣ x+1 := by omega
    simp [succCost,baseCost,h,padicValNat.eq_zero_of_not_dvd hodd]
  · simpa [succCost,baseCost,h] using primepower_successor_capacity hx h

theorem sum_succCosts (xs : List ℕ) :
    padicValNat 2 (xs.map (·+1)).prod = (xs.map succCost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hpos : 0 < (xs.map (·+1)).prod := List.prod_pos (by
      intro y hy; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy; omega)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,padicValNat.mul (by omega : x+1≠0) hpos.ne',ih,succCost]

theorem sum_budget_upper {xs : List ℕ} {F : Finset ℕ} {t : ℕ}
    (hp : ∀ x ∈ xs, IsPrimePow x) (hn : (xs.map Nat.minFac).Nodup)
    (hs : F ⊆ bases xs) (hb : ∀ x ∈ xs, x.minFac ∉ F → succCost x ≤ t) :
    (xs.map succCost).sum ≤ (xs.length-F.card)*t + ∑ p∈F,baseCost p := by
  induction xs generalizing F with
  | nil =>
    have hh : F=∅ := by simpa [bases] using hs
    simp [hh]
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have hsub : F.erase x.minFac ⊆ bases xs := by
      intro p hh
      obtain ⟨hneq,hF⟩ := mem_erase.mp hh
      simpa [bases,hneq] using hs hF
    have ih' := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) hn'.2 hsub (by
      intro y hy hnot
      apply hb y (List.mem_cons_of_mem _ hy)
      intro hm
      apply hnot
      apply mem_erase.mpr
      exact ⟨fun he => hn'.1 (List.mem_map.mpr ⟨y,hy,he⟩),hm⟩)
    by_cases hm : x.minFac ∈ F
    · have hc : (x::xs).length-F.card = xs.length-(F.erase x.minFac).card := by
        have := card_erase_add_one hm
        simp only [List.length_cons]; omega
      have hh := succCost_le_baseCost (hp x List.mem_cons_self)
      simpa only [hc,←sum_erase_add _ _ hm,List.map_cons,List.sum_cons,Nat.add_assoc] using
        show succCost x + (xs.map succCost).sum ≤ ((xs.length-(F.erase x.minFac).card)*t +
          (∑ p∈F.erase x.minFac,baseCost p)) + baseCost x.minFac by omega
    · rw [erase_eq_of_notMem hm] at ih' hsub
      have hc : (x::xs).length-F.card = xs.length-F.card+1 := by
        have := required_card_le hsub
        simp only [List.length_cons]; omega
      have hh := hb x List.mem_cons_self hm
      simp only [List.map_cons,List.sum_cons,hc,Nat.add_mul,one_mul]
      omega

theorem tail_even_input {k lo P Q A : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hlow : ∀ x ∈ xs, x.minFac=2 → 2^A ≤ x) :
    padicValNat 2 P + (if 2∈used then 0 else A) ≤ padicValNat 2 Q + (xs.map succCost).sum := by
  have he := tail_budget_valuation h hp hq
  rw [sum_succCosts] at he
  rw [he]
  apply Nat.add_le_add_left
  split
  next => omega
  next hnot =>
    obtain ⟨x,hx,hb⟩ := List.mem_map.mp ((List.mem_append.mp h.two).resolve_left hnot)
    obtain ⟨p,e,hp',he',rfl⟩ := (isPrimePow_nat_iff x).mp (h.powers x hx)
    have hx2 := hlow _ hx hb
    rw [hp'.pow_minFac he'.ne'] at hb
    subst p
    have hAe := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hx2
    have hd := (pow_dvd_pow (2:ℕ) hAe).trans (List.dvd_prod hx)
    have hxs : 0 < xs.prod := List.prod_pos (fun y hy => (h.powers y hy).one_lt.trans' (by decide))
    exact (padicValNat_dvd_iff_le hxs.ne').mp hd

theorem exists_optional_capacity {k lo P Q A t : ℕ} {used xs : List ℕ} {F : Finset ℕ}
    (h : Tail k lo P Q used xs) (hp : P≠0) (hq : Q≠0)
    (hu : ∀ x ∈ xs, x.minFac=2 → 2^A ≤ x) (hs : F ⊆ bases xs)
    (hind : padicValNat 2 Q + ((k-F.card)*(t-1) + ∑ p∈F,baseCost p) <
      padicValNat 2 P + (if 2∈used then 0 else A)) :
    ∃ x ∈ xs, x.minFac ∉ F ∧ 2^t ≤ x+1 := by
  by_contra! hall
  have he := tail_even_input h hp hq hu
  have hb := sum_budget_upper h.powers (List.nodup_append.mp h.distinct).2.1 hs (t:=t-1) (by
    intro x hx hF
    have hl := hall x hx hF
    have hn := Nat.le_of_dvd (Nat.succ_pos x) (pow_padicValNat_dvd (p:=2) (n:=x+1))
    by_contra! hbig
    have := Nat.pow_le_pow_right (by decide : 0<2) (show t ≤ succCost x by omega)
    change _ ≤ 2^(padicValNat 2 (x+1)) at this
    omega)
  rw [h.length_eq] at hb
  omega

end OMA.ComponentSearch
end

section
/- Abundancy with one additional large component forced by the two-adic valuation budget. -/
namespace OMA.ComponentSearch
open Finset

theorem forcedWeight_le {k lo P Q A p : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P)
    (h2 : ∀ y ∈ xs, y.minFac=2 → 2^A ≤ y) {x : ℕ} (hx : x∈xs) (hb : x.minFac=p) :
    firstForcedPower lo Q (2^A) p ≤ x := by
  obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff _).mp (h.powers x hx)
  have heq := hq.pow_minFac he.ne'
  rw [heq] at hb
  subst p
  have hd := h.lower_power hc hq (e:=padicValNat q Q) (.inl pow_padicValNat_dvd) hx heq
  apply Nat.pow_le_pow_right hq.pos
  apply max_le ((Nat.pow_le_pow_iff_right hq.one_lt).mp hd)
  apply Nat.clog_le_of_le_pow
  apply max_le (h.floor _ hx)
  by_cases hh : q=2
  · simpa [hh] using h2 _ hx (heq.trans hh)
  · simp [hh]

theorem anonymous_abundance {k lo P Q A W x : ℕ} {used xs : List ℕ} {S : Finset ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P)
    (h2 : ∀ y ∈ xs, y.minFac=2 → 2^A ≤ y) (hs : S ⊆ bases xs)
    (hx : x ∈ xs) (hout : x.minFac ∉ S) (hW : W ≤ x) :
    P * lo^(k-(S.card+1)) * (W * ∏ p∈S,firstForcedPower lo Q (2^A) p) ≤
      Q * (lo+1)^(k-(S.card+1)) * ((W+1) * ∏ p∈S,(firstForcedPower lo Q (2^A) p+1)) := by
  let w := fun p => if p=x.minFac then W else firstForcedPower lo Q (2^A) p
  have hb : x.minFac ∈ bases xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hi := h.forced_bound (insert x.minFac S) w (Finset.insert_subset hb hs) (by
    intro y hy hy'
    by_cases hh : y.minFac=x.minFac
    · have heq := List.inj_on_of_nodup_map (List.nodup_append.mp h.distinct).2.1 hy hx hh
      simpa [w,hh,heq] using hW
    · simpa [w,hh] using forcedWeight_le h hc h2 hy rfl)
  rw [card_insert_of_notMem hout,prod_insert hout,prod_insert hout] at hi
  have hprod : (∏ p∈S,w p) = ∏ p∈S,firstForcedPower lo Q (2^A) p := by
    apply prod_congr rfl
    intro p hp
    simp [w,show p≠x.minFac by intro hh; exact hout (hh ▸ hp)]
  have hsucc : (∏ p∈S,(w p+1)) = ∏ p∈S,(firstForcedPower lo Q (2^A) p+1) := by
    apply prod_congr rfl
    intro p hp
    simp [w,show p≠x.minFac by intro hh; exact hout (hh ▸ hp)]
  simpa only [hprod,hsucc,w,if_pos rfl] using hi

def capacityCut (k U P Q A : ℕ) (used F : List ℕ) : Bool :=
  let S := F.toFinset
  let input := padicValNat 2 P + (if 2∈used then 0 else A)
  let provided := padicValNat 2 Q + ∑ p∈S,baseCost p
  let d := k-S.card
  if d=0 then decide (provided < input)
  else
    let t := (input-provided+d-1)/d
    let W := max U (2^t-1)
    let w := firstForcedPower U Q (2^A)
    decide (provided + d*(t-1) < input) &&
      decide (Q*(U+1)^(k-(S.card+1))*((W+1)*∏ p∈S,(w p+1)) <
        P*U^(k-(S.card+1))*(W*∏ p∈S,w p))

theorem capacityCut_false {k lo P Q A U : ℕ} {used xs F : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P≠0) (hq : Q≠0) (hc : Q.Coprime P)
    (h2 : ∀ y ∈ xs, y.minFac=2 → 2^A ≤ y) (hs : F.toFinset ⊆ bases xs)
    (hu : ∀ y ∈ xs, U ≤ y) : capacityCut k U P Q A used F = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  let S := F.toFinset
  have h' : Tail k U P Q used xs := {h with floor:=hu}
  unfold capacityCut at hh
  dsimp only at hh
  split at hh
  next hz =>
    have hh' := of_decide_eq_true hh
    obtain ⟨x,hx,hout,_⟩ := exists_optional_capacity h hp hq h2 hs (t:=1) (by simpa using hh')
    have hm : x.minFac ∈ bases xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hc' := required_card_le (Finset.insert_subset hm hs)
    rw [card_insert_of_notMem hout,h.length_eq] at hc'
    omega
  next hz =>
    obtain ⟨hind,hlt⟩ := Bool.and_eq_true_iff.mp hh
    have hind' := of_decide_eq_true hind
    let input := padicValNat 2 P + (if 2∈used then 0 else A)
    let provided := padicValNat 2 Q + ∑ p∈S,baseCost p
    let d := k-S.card
    let t := (input-provided+d-1)/d
    have he : padicValNat 2 Q + ((k-S.card)*(t-1)+∑ p∈S,baseCost p) < input := by
      simpa only [input,provided,d,S,t,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hind'
    obtain ⟨x,hx,hout,hbig⟩ := exists_optional_capacity h hp hq h2 hs he
    have hw : max U (2^t-1) ≤ x := max_le (hu x hx) (by omega)
    have hab := anonymous_abundance h' hc h2 hs hx hout hw
    exact (not_lt_of_ge hab) (of_decide_eq_true hlt)

end OMA.ComponentSearch
end

section
/- Pairwise coprime divisors consume distinct prime-power components, even when their primality is unknown. -/
namespace OMA.ComponentSearch

theorem block_bases_nodup {ds : List ℕ} (hlarge : ∀ d ∈ ds, 1<d)
    (hco : ds.Pairwise Nat.Coprime) : (ds.map Nat.minFac).Nodup := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hleft,hrest⟩ := List.pairwise_cons.mp hco
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun u hu => hlarge u (List.mem_cons_of_mem _ hu)) hrest⟩
    intro hm
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    have h1 := Nat.eq_one_of_dvd_coprimes (hleft u hu) (Nat.minFac_dvd d)
      (show d.minFac ∣ u from he ▸ Nat.minFac_dvd u)
    exact (Nat.minFac_prime (ne_of_gt (hlarge d List.mem_cons_self))).ne_one h1

theorem block_bases_in_tail {k lo P Q : ℕ} {used xs ds : List ℕ} (h : Tail k lo P Q used xs)
    (hc : Q.Coprime P) (hdiv : ∀ d ∈ ds, 1<d ∧ d ∣ Q) :
    (ds.map Nat.minFac).toFinset ⊆ bases xs := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  have ⟨hl,hQ⟩ := hdiv d hd
  have hdvd : Q ∣ xs.prod := hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
  exact base_of_dvd_prod (Nat.minFac_prime (ne_of_gt hl)) h.powers
    ((Nat.minFac_dvd d).trans (hQ.trans hdvd))

theorem blocks_count_le {k lo P Q : ℕ} {used xs ds : List ℕ} (h : Tail k lo P Q used xs)
    (hc : Q.Coprime P) (hdiv : ∀ d ∈ ds, 1<d ∧ d ∣ Q)
    (hco : ds.Pairwise Nat.Coprime) : ds.length ≤ k := by
  have hn := block_bases_nodup (fun d hd => (hdiv d hd).1) hco
  have he := required_card_le (block_bases_in_tail h hc hdiv)
  simpa only [List.toFinset_card_of_nodup hn,List.length_map,h.length_eq] using he


end OMA.ComponentSearch
end

section
/- Inexpensive capacity tests for composite divisors of the new denominator. -/
namespace OMA.ComponentSearch

def blockOverflow (k Q : ℕ) (blocks : List ℕ) : Bool :=
  decide (k < blocks.length) && blocks.all (fun d => 1 < d && Q%d == 0)
    && decide (blocks.Pairwise Nat.Coprime)

theorem blockOverflow_false {k lo P Q : ℕ} {used xs ds : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P) : blockOverflow k Q ds = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [blockOverflow,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hl,hd⟩,hc'⟩ := hh
  have H := blocks_count_le h hc (ds := ds) (fun d hd' => by
    have he := List.all_eq_true.mp hd d hd'
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
    exact ⟨he.1,Nat.dvd_of_mod_eq_zero he.2⟩) hc'
  omega


end OMA.ComponentSearch
end

section
/- A finite search obligation with the even power removed and the original integer recorded. -/
namespace OMA.ComponentSearch

structure OddSeed where
  lo : ℕ
  P : ℕ
  Q : ℕ
  used : List ℕ
deriving Repr

structure OddSeed.Real (s : OddSeed) (k : ℕ) (xs : List ℕ) : Prop where
  tail : Tail k s.lo s.P s.Q s.used xs
  positive : 0 < s.Q
  cop : s.Q.Coprime s.P
  hasTwo : 2 ∈ s.used
  primes : primeList s.used
  numerator : ∀ p, p.Prime → p ∣ s.P → p ∈ s.used


end OMA.ComponentSearch
end

section
/- Checked inexpensive necessary conditions for any genuine odd suffix. -/
namespace OMA.ComponentSearch

def OddSeed.trivialReject (s : OddSeed) (k : ℕ) := earlyEven k s.P s.Q s.used.prod

theorem OddSeed.Real.trivialReject_false {s : OddSeed} {k : ℕ} {xs : List ℕ}
    (h : s.Real (k+1) xs) : s.trivialReject (k+1) = false := by
  obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs≠[] by
    intro he; have := h.tail.length_eq; simp_all)
  exact earlyEven_false h.tail h.cop h.positive h.primes h.hasTwo

def candidateBlocks (Q : ℕ) (raw : List ℕ) : List ℕ :=
  raw.foldl (fun kept b =>
    let d := Q.gcd b
    if 1 < d && d.Coprime kept.prod then d::kept else kept) []


end OMA.ComponentSearch
end

section
/- Candidate bounds for odd suffixes, including an endpoint search when no seed prime is available. -/
namespace OMA.ComponentSearch

def OddSeed.cut (s : OddSeed) (k U : ℕ) (F : List ℕ) : Bool :=
  impossibleAt k U s.P s.Q F || capacityCut k U s.P s.Q 0 s.used F

theorem OddSeed.Real.cut_false {s : OddSeed} {k U : ℕ} {xs F : List ℕ}
    (h : s.Real k xs) (hp : s.P≠0) (hs : F.toFinset ⊆ bases xs)
    (hu : ∀ y ∈ xs, U ≤ y) : s.cut k U F = false := by
  have hmin (x : ℕ) (hx : x∈xs) (_ : x.minFac=2) : 2^0 ≤ x := by
    have := (h.tail.powers _ hx).one_lt; omega
  simp only [OddSeed.cut,impossibleAt_false_of_tail h.tail h.cop hs hu 0 (by simp),Bool.false_or,
    capacityCut_false h.tail hp h.positive.ne' h.cop hmin hs hu]

def OddSeed.choices (s : OddSeed) (k cutoffHint scanLimit : ℕ) (F : List ℕ) : Option (List ℕ) :=
  if k=1 then some [s.Q/(s.P-s.Q)]
  else if k=2 && (!F.isEmpty || s.Q==1) then twoKnown s.P s.Q F
  else
    let top := upper k s.P s.Q + 1
    let u := if cutoffHint=0 then bisect (fun U => s.cut k U F) (top.log2+1) s.lo top else cutoffHint
    if s.cut k u F && (k ≤ F.length || u-s.lo ≤ scanLimit) then
      some (candidates k s.lo (u-1) s.P F s.used)
    else none

theorem OddSeed.Real.choices_complete {s : OddSeed} {k guess scanLimit x : ℕ} {ys F opts : List ℕ}
    (h : s.Real k (x::ys)) (hp : primeList F) (hs : F.toFinset ⊆ bases (x::ys)) (hn : F.Nodup)
    (hw : s.choices k guess scanLimit F = some opts) : x ∈ opts := by
  have hlt := below_target h.tail h.positive
  unfold OddSeed.choices at hw
  split at hw
  next hk =>
    have he : evenChoices guess k s.lo s.P s.Q F s.used = some opts := by simpa [evenChoices,hk] using hw
    exact evenChoices_complete h.tail hn hp hs h.cop h.positive h.numerator he
  next hk =>
    split at hw
    next hh =>
      have hk2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
      have he : evenChoices guess k s.lo s.P s.Q F s.used = some opts := by simpa [evenChoices,hk,hk2] using hw
      exact evenChoices_complete h.tail hn hp hs h.cop h.positive h.numerator he
    next =>
      let top := upper k s.P s.Q + 1
      let u := if guess=0 then bisect (fun U => s.cut k U F) (top.log2+1) s.lo top else guess
      change (if s.cut k u F && (k ≤ F.length || u-s.lo ≤ scanLimit) then
        some (candidates k s.lo (u-1) s.P F s.used) else none) = some opts at hw
      split at hw
      next hh =>
        rw [← Option.some.inj hw]
        apply candidates_complete h.tail hn hs (by omega) h.numerator
        obtain ⟨hh,_⟩ := Bool.and_eq_true_iff.mp hh
        suffices x<u by omega
        by_contra! hxu
        have hy (y : ℕ) (hy : y∈x::ys) : u≤y := by
          rcases List.mem_cons.mp hy with rfl|hm
          · exact hxu
          · exact hxu.trans ((List.pairwise_cons.mp h.tail.ordered).1 _ hm).le
        simp [h.cut_false (by omega) hs hy] at hh
      next => contradiction

def OddSeed.child (s : OddSeed) (x : ℕ) : OddSeed :=
  let g := (s.P*x).gcd (s.Q*(x+1))
  ⟨x+1,s.P*x/g,s.Q*(x+1)/g,s.used++[x.minFac]⟩

theorem OddSeed.Real.child {s : OddSeed} {k x : ℕ} {ys : List ℕ} (h : s.Real (k+1) (x::ys)) :
    (s.child x).Real k ys := by
  let g := (s.P*x).gcd (s.Q*(x+1))
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos h.positive (Nat.succ_pos x))
  have hpp := h.tail.powers _ List.mem_cons_self
  refine ⟨tail_step h.tail hg (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm,
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos h.positive (Nat.succ_pos x)) (Nat.gcd_dvd_right _ _)) hg,
    (Nat.coprime_div_gcd_div_gcd hg).symm,List.mem_append_left _ h.hasTwo,?_,?_⟩
  · intro p hm
    rcases List.mem_append.mp hm with hm|hm
    · exact h.primes p hm
    · obtain rfl := List.mem_singleton.mp hm
      exact Nat.minFac_prime (ne_of_gt hpp.one_lt)
  · intro p hp hd
    have hv := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (s.P*x) (s.Q*(x+1))))
    rcases hp.dvd_mul.mp hv with hv|hv
    · exact List.mem_append_left _ (h.numerator p hp hv)
    · simp [OddSeed.child,base_of_dvd_component hp hpp hv]

end OMA.ComponentSearch
end

section
/- Certified classification of an odd suffix, including its permitted product. -/
namespace OMA.ComponentSearch

def targetAfter (target x : ℕ) := if x ∣ target then target/x else 0

theorem targetAfter_ne {x target : ℕ} {ys : List ℕ} (hy : 0<ys.prod)
    (hn : (x::ys).prod ≠ target) : ys.prod ≠ targetAfter target x := by
  intro he
  unfold targetAfter at he
  split at he
  next hd =>
    apply hn
    rw [List.prod_cons,he,Nat.mul_div_cancel' hd]
  next => omega

def oddSearch (guess : ℕ → OddSeed → ℕ) (scanLimit : ℕ) (raw : List ℕ) :
    ℕ → OddSeed → List ℕ → ℕ → Bool
  | 0, s, _, target => s.P != s.Q || target == 1
  | k+1, s, hints, target =>
    if s.trivialReject (k+1) then true
    else if blockOverflow (k+1) s.Q (candidateBlocks s.Q (hints++raw)) then true
    else
      let F := forcedHints s.Q hints
      if decide (k+1 < F.length) || s.cut (k+1) s.lo F then true
      else match s.choices (k+1) (guess (k+1) s) scanLimit F with
        | none => false
        | some opts => opts.all fun x =>
          if fastUsable 0 s.lo s.used x then
            oddSearch guess scanLimit raw k (s.child x) ((x+1).primeFactorsList++hints) (targetAfter target x)
          else true

theorem oddSearch_sound {guess : ℕ → OddSeed → ℕ} {limit k target : ℕ} {raw hints xs : List ℕ}
    {s : OddSeed} (h : s.Real k xs) (hh : primeList hints) (hne : xs.prod ≠ target) :
    oddSearch guess limit raw k s hints target = false := by
  induction k generalizing s xs hints target with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp h.tail.length_eq
    subst xs
    have he : s.Q = s.P := by simpa using h.tail.balance
    simp [oddSearch,he,show target≠1 by simpa [eq_comm] using hne]
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs≠[] by
      intro he; have := h.tail.length_eq; simp_all)
    rw [oddSearch,h.trivialReject_false,blockOverflow_false h.tail h.cop]
    simp only [Bool.false_eq_true,reduceIte]
    let F := forcedHints s.Q hints
    have hF : F.toFinset ⊆ bases (x::ys) := forcedHints_subset h.tail h.cop hh
    have hn : F.Nodup := List.nodup_dedup _
    have hfpr : primeList F := by
      intro p hm; exact hh p (List.mem_filter.mp (List.mem_dedup.mp hm)).1
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,h.tail.length_eq] at hcount
    have hpos := below_target h.tail h.positive
    have hcut := h.cut_false (by omega) hF h.tail.floor
    change (if decide (k+1 < F.length) || s.cut (k+1) s.lo F then _ else _) = false
    simp only [Nat.not_lt.mpr hcount,decide_false,Bool.false_or,hcut,Bool.false_eq_true,reduceIte]
    split
    next => rfl
    next opts he =>
      apply Bool.eq_false_iff.mpr
      intro ha
      have hx := h.choices_complete hfpr hF hn he
      have hx' := List.all_eq_true.mp ha x hx
      obtain ⟨hpp,hlo,hbase⟩ := next_primepow h.tail
      have huse : fastUsable 0 s.lo s.used x = true := by
        rw [fastUsable_eq h.primes]
        exact decide_eq_true ⟨hlo,hpp,hbase,by simp⟩
      simp only [huse,reduceIte] at hx'
      have hpri : primeList ((x+1).primeFactorsList++hints) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact Nat.prime_of_mem_primeFactorsList hm
        · exact hh p hm
      have hys : 0<ys.prod := List.prod_pos (fun y hy => (h.child.tail.powers _ hy).one_lt.trans' (by decide))
      have hrec := ih h.child hpri (targetAfter_ne hys hne)
      exact Bool.noConfusion (hx'.symm.trans hrec)

end OMA.ComponentSearch
end

section
/- Removing a forced component without assuming it comes next in increasing order. -/
namespace OMA.ComponentSearch

theorem tail_remove {k lo P Q z P' Q' g : ℕ} {used xs : List ℕ}
    (h : Tail (k+1) lo P Q used xs) (hz : z ∈ xs) (hg : 0 < g)
    (hp : P*z = P'*g) (hq : Q*(z+1) = Q'*g) :
    Tail k lo P' Q' (used++[z.minFac]) (xs.erase z) := by
  have he := List.perm_cons_erase hz
  have hm := (he.map Nat.minFac).append_left used
  have ho := h.ordered.sublist (show (xs.erase z).Sublist xs from List.erase_sublist)
  refine ⟨ho,?_,fun y hy => h.floor y (List.mem_of_mem_erase hy),
    fun y hy => h.powers y (List.mem_of_mem_erase hy),?_,?_,?_⟩
  · have hl := he.length_eq
    have hk := h.length_eq
    simp only [List.length_cons] at hl
    omega
  · simpa [List.append_assoc] using hm.nodup_iff.mp h.distinct
  · simpa [List.append_assoc] using hm.mem_iff.mp h.two
  · have hb := h.balance
    rw [(he.map (·+1)).prod_eq,he.prod_eq] at hb
    simp only [List.map_cons,List.prod_cons,← Nat.mul_assoc,hp,hq] at hb
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa only [Nat.mul_left_comm, Nat.mul_assoc,
      Nat.mul_comm] using hb)


end OMA.ComponentSearch
end

section
/- Sorted prime-power components and the equation used by the exhaustive component search. -/
namespace OMA.ComponentSearch

open Finset
private theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hc := FixedDyadic.at_least_two hn
  have hb := OddUnitaryComponents.bases_of_balance (k:=n.primeFactors.card-1) hn.2.ne'
    (by omega) (by omega) (OddUnitaryComponents.upy_formula n hn)
  exact Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne' |>.mpr hb.exp_pos

def components (n : ℕ) : Finset ℕ := n.primeFactors.image fun p => p ^ n.factorization p

def componentList (n : ℕ) : List ℕ := (components n).sort

theorem component_minFac {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (p ^ n.factorization p).minFac = p := by
  apply (Nat.prime_of_mem_primeFactors hp).pow_minFac
  apply Finsupp.mem_support_iff.mp
  rwa [Nat.support_factorization]

theorem component_inj {n : ℕ} :
    Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq he
  simpa only [component_minFac hp, component_minFac hq] using congrArg Nat.minFac he

theorem mem_componentList {x n : ℕ} :
    x ∈ componentList n ↔ ∃ p ∈ n.primeFactors, p ^ n.factorization p = x := by
  simp [componentList,components]

theorem prod_map_componentList (n : ℕ) (f : ℕ → ℕ) :
    ((componentList n).map f).prod = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  unfold componentList
  rw [← List.prod_toFinset f ((components n).sort_nodup (· ≤ ·))]
  simp only [sort_toFinset,components]
  exact prod_image component_inj

/-- The list data used to enumerate unitary perfect numbers with b odd prime factors. -/
structure Valid (b : ℕ) (L : List ℕ) : Prop where
  increasing : L.Pairwise (· < ·)
  length_eq : L.length = b+1
  primePower : ∀ x ∈ L, IsPrimePow x
  ge_two : ∀ x ∈ L, 2 ≤ x
  distinctBases : (L.map Nat.minFac).Nodup
  containsTwo : 2 ∈ L.map Nat.minFac
  balance : (L.map (·+1)).prod = 2 * L.prod

theorem prod_componentList {n : ℕ} (hn : n ≠ 0) : (componentList n).prod = n := by
  simpa using (prod_map_componentList n id).trans ((Nat.prod_primeFactors_pow_factorization hn).symm)

theorem component_spec {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) : Valid b (componentList n) := by
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hpowers : ∀ x ∈ componentList n, IsPrimePow x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_componentList.mp hx
    apply (isPrimePow_nat_iff _).mpr
    refine ⟨p,_,Nat.prime_of_mem_primeFactors hp,?_,rfl⟩
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  refine ⟨(components n).sortedLT_sort.pairwise, ?_, hpowers, ?_, ?_, ?_, ?_⟩
  · rw [componentList, length_sort, components, card_image_of_injOn component_inj]
    have := card_erase_add_one htwo
    omega
  · intro x hx
    exact (hpowers x hx).one_lt
  · apply List.Nodup.map_on _ ((components n).sort_nodup _)
    intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := mem_componentList.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_componentList.mp hy
    rw [component_minFac hp,component_minFac hq] at he
    rw [he]
  · exact List.mem_map.mpr ⟨_,mem_componentList.mpr ⟨2,htwo,rfl⟩,component_minFac htwo⟩
  · rw [prod_componentList h.2.ne',prod_map_componentList]
    simpa only [add_comm] using OddUnitaryComponents.upy_formula _ h

theorem lower_bound_two {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) :
    b - 1 ≤ n.factorization 2 := by
  let v := fun q : ℕ => (1 + q ^ n.factorization q).factorization 2
  have hl : b ≤ ∑ q ∈ n.primeFactors, v q := by
    calc
      b = ∑ _q ∈ n.primeFactors.erase 2, 1 := by simp [hb]
      _ ≤ ∑ q ∈ n.primeFactors.erase 2, v q := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp2,hm⟩ := mem_erase.mp hp
        have ho := ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hp2).pow (n := n.factorization p)
        apply Nat.prime_two.dvd_iff_one_le_factorization (by positivity) |>.mp
        simpa [add_comm] using even_iff_two_dvd.mp ho.add_one
      _ ≤ ∑ q ∈ n.primeFactors, v q := sum_le_sum_of_subset (erase_subset _ _)
  dsimp [v] at hl
  rw [← Nat.factorization_prod_apply (fun p _ => by positivity),OddUnitaryComponents.upy_formula _ h,
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at hl
  omega

end OMA.ComponentSearch
end

section
/- Initial residual state for the exhaustive search of prime-power components. -/
namespace OMA.ComponentSearch

theorem initial_tail {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) :
    Tail (b+1) 2 2 1 [] (componentList n) := by
  let H := component_spec h hb
  exact ⟨H.increasing,H.length_eq,H.ge_two,H.primePower,H.distinctBases,H.containsTwo,
    by simpa using H.balance⟩


end OMA.ComponentSearch
end

section
/- Small fixed binary exponents in the independently developed odd-component search. -/
namespace OMA.ComponentSearch
def fixedStart (a : ℕ) : OddSeed := ⟨2,2^(a+1),2^a+1,[2]⟩
def fixedDecision (a k : ℕ) :=
  oddSearch (fun _ _=>0) 100000 [] k (fixedStart a) (2^a+1).primeFactorsList 0
end OMA.ComponentSearch
end

section
namespace OMA.ComponentSearch
theorem fixed_a_exclusion {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=a)
    (checks : ∀k≤a+1, fixedDecision a k=true) : False := by
  let b:=(n.primeFactors.erase 2).card
  let z:=2^a
  have htwo : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hapos : 0<a := by
    rw [←ha]
    exact Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htwo)
  have hz : z∈componentList n := mem_componentList.mpr ⟨2,htwo,by simp [z,ha]⟩
  have hmn : z.minFac=2 := Nat.prime_two.pow_minFac hapos.ne'
  have hh:=tail_remove (g:=1) (P':=2^(a+1)) (Q':=z+1) (initial_tail hn (b:=b) rfl) hz
    (by decide) (by simp [z,pow_succ,Nat.mul_comm]) (by simp)
  simp only [hmn,List.nil_append] at hh
  let xs:=(componentList n).erase z
  have hp : (z+1).Coprime (2^(a+1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply Nat.coprime_two_left.mpr
    have he : Even z := Even.pow_of_ne_zero (by decide : Even 2) hapos.ne'
    exact he.add_one
  have hreal : (fixedStart a).Real b xs := by
    refine ⟨hh,Nat.succ_pos _,hp,by simp [fixedStart],?_,?_⟩
    · intro p hm
      have h1 : p=2 := List.mem_singleton.mp hm
      exact h1 ▸ Nat.prime_two
    · intro p hpr hd
      exact List.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd))
  have hpos : 0<xs.prod := List.prod_pos fun y hy => (hh.powers y hy).one_lt.trans' (by decide)
  have hfalse:=oddSearch_sound (guess:=fun _ _=>0) (limit:=100000) (raw:=[])
    (hints:=(z+1).primeFactorsList) hreal (fun _ hm=>Nat.prime_of_mem_primeFactorsList hm) hpos.ne'
  have hbound:=lower_bound_two hn (b:=b) rfl
  have hcheck:=checks b (by omega)
  change fixedDecision a b=false at hfalse
  exact Bool.noConfusion (hfalse.symm.trans hcheck)
end OMA.ComponentSearch
end

section
namespace OMA.ComponentSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_0 : fixedDecision 12 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_1 : fixedDecision 12 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_2 : fixedDecision 12 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_3 : fixedDecision 12 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_4 : fixedDecision 12 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_5 : fixedDecision 12 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_6 : fixedDecision 12 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_7 : fixedDecision 12 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_8 : fixedDecision 12 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_9 : fixedDecision 12 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_10 : fixedDecision 12 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_11 : fixedDecision 12 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_12 : fixedDecision 12 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check12_13 : fixedDecision 12 13=true := by decide +kernel

theorem exclude_twelve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=12) : False := by
  apply fixed_a_exclusion hn ha
  intro k hk
  interval_cases k
  · exact check12_0
  · exact check12_1
  · exact check12_2
  · exact check12_3
  · exact check12_4
  · exact check12_5
  · exact check12_6
  · exact check12_7
  · exact check12_8
  · exact check12_9
  · exact check12_10
  · exact check12_11
  · exact check12_12
  · exact check12_13

theorem classify_thirteen (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2≤13) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  by_cases h : n.factorization 2≤11
  · exact FixedDyadic.classify_eleven n hn h
  by_cases h12 : n.factorization 2=12
  · exact (exclude_twelve hn h12).elim
  have h13 : n.factorization 2=13 := by omega
  apply FixedDyadic.classified_of_check hn
  rw [h13]
  exact FixedDyadic.check_a13
end OMA.ComponentSearch
end


/-! Additional fixed dyadic exclusions. CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_0 : fixedDecision 15 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_1 : fixedDecision 15 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_2 : fixedDecision 15 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_3 : fixedDecision 15 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_4 : fixedDecision 15 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_5 : fixedDecision 15 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_6 : fixedDecision 15 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_7 : fixedDecision 15 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_8 : fixedDecision 15 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_9 : fixedDecision 15 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_10 : fixedDecision 15 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_11 : fixedDecision 15 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_12 : fixedDecision 15 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_13 : fixedDecision 15 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_14 : fixedDecision 15 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_15 : fixedDecision 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check15_16 : fixedDecision 15 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem exclude_15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = 15) : False := by
  apply fixed_a_exclusion hn ha
  intro k hk
  interval_cases k
  · exact check15_0
  · exact check15_1
  · exact check15_2
  · exact check15_3
  · exact check15_4
  · exact check15_5
  · exact check15_6
  · exact check15_7
  · exact check15_8
  · exact check15_9
  · exact check15_10
  · exact check15_11
  · exact check15_12
  · exact check15_13
  · exact check15_14
  · exact check15_15
  · exact check15_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_0 : fixedDecision 17 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_1 : fixedDecision 17 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_2 : fixedDecision 17 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_3 : fixedDecision 17 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_4 : fixedDecision 17 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_5 : fixedDecision 17 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_6 : fixedDecision 17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_7 : fixedDecision 17 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_8 : fixedDecision 17 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_9 : fixedDecision 17 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_10 : fixedDecision 17 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_11 : fixedDecision 17 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_12 : fixedDecision 17 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_13 : fixedDecision 17 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_14 : fixedDecision 17 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_15 : fixedDecision 17 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_16 : fixedDecision 17 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_17 : fixedDecision 17 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem check17_18 : fixedDecision 17 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem exclude_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = 17) : False := by
  apply fixed_a_exclusion hn ha
  intro k hk
  interval_cases k
  · exact check17_0
  · exact check17_1
  · exact check17_2
  · exact check17_3
  · exact check17_4
  · exact check17_5
  · exact check17_6
  · exact check17_7
  · exact check17_8
  · exact check17_9
  · exact check17_10
  · exact check17_11
  · exact check17_12
  · exact check17_13
  · exact check17_14
  · exact check17_15
  · exact check17_16
  · exact check17_17
  · exact check17_18

end OMA.ComponentSearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R2.H1 := by
  intro n hn hlower hodd
  rw [← Nat.factorization_def n Nat.prime_two] at hlower hodd ⊢
  by_contra! hupper
  by_cases hsmall : n.factorization 2 ≤ 13
  · rcases OMA.ComponentSearch.classify_thirteen n hn hsmall with rfl | rfl | rfl | rfl
    · exact (by decide +kernel : ¬ 7 ≤ Nat.factorization 6 2) hlower
    · exact (by decide +kernel : ¬ 7 ≤ Nat.factorization 60 2) hlower
    · exact (by decide +kernel : ¬ 7 ≤ Nat.factorization 90 2) hlower
    · exact (by decide +kernel : ¬ 7 ≤ Nat.factorization 87360 2) hlower
  obtain ⟨k, hk⟩ := hodd
  by_cases h15 : n.factorization 2 = 15
  · exact OMA.ComponentSearch.exclude_15 hn h15
  exact OMA.ComponentSearch.exclude_17 hn (by omega)
