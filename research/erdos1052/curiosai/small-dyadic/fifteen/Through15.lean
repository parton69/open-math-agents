import FormalConjectures.ErdosProblems.«1052»
import Mathlib

/-!
# The four unitary perfect numbers with dyadic exponent at most thirteen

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

namespace OMA.UnitarySearch

/-- Enumerate p-powers up to both an absolute size limit and an exponent limit. -/
def cappedPowers (p hi cap : ℕ) : List ℕ :=
  (List.range (min cap (Nat.log p hi) + 1)).map (p ^ ·)

theorem cappedPowers_complete {p hi cap e : ℕ} (hp : 1 < p)
    (he : e ≤ cap) (hu : p^e ≤ hi) : p^e ∈ cappedPowers p hi cap := by
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le
    (le_min he (Nat.le_log_of_pow_le hp hu))),rfl⟩

def smoothCapped (cap : ℕ → ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (cappedPowers p hi (cap p)).flatMap fun u =>
      (smoothCapped cap ps (hi / u)).map (u * ·)

theorem smoothCapped_complete {F : List ℕ} {cap : ℕ → ℕ} {x hi : ℕ}
    (hx : 0 < x) (hu : x ≤ hi) (hs : ∀ p, p.Prime → p ∣ x → p ∈ F)
    (hc : ∀ p ∈ F, x.factorization p ≤ cap p) : x ∈ smoothCapped cap F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smoothCapped,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hvx : v ∣ x := Nat.ordCompl_dvd x p
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans hvx)) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ cappedPowers p hi (cap p) := by
        by_cases hp : p.Prime
        · exact cappedPowers_complete hp.one_lt (hc p (by simp)) hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega),by simp [u,he]⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup ?_,huv⟩⟩
      · exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)
      · intro r hr
        exact ((Nat.factorization_le_iff_dvd hv.ne' hx.ne').mpr hvx r).trans
          (hc r (List.mem_cons_of_mem p hr))

end OMA.UnitarySearch

/- If only one optional base remains, cap the external prime valuations of its successor. -/
namespace OMA.ComponentSearch
open OMA.UnitarySearch

def cappedCandidates (k lo hi P : ℕ) (F hints : List ℕ) : List ℕ :=
  let powersOf := F.flatMap fun p => powers p lo hi
  if k ≤ F.length then powersOf
  else if k ≤ F.length+1 then powersOf ++
    ((smoothCapped (fun p => if p∈F then Nat.log p (hi+1) else padicValNat p P)
      (F ++ hints.filter (fun p => p ∣ P ∧ p ∉ F)) (hi+1)).map (·-1)).filter (lo ≤ ·)
  else List.range' lo (hi+1-lo)

theorem cappedCandidates_complete {k lo hi P Q x : ℕ} {F hints used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup)
    (hsub : F.toFinset ⊆ bases (x::xs))
    (hP : P ≠ 0) (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints)
    (hu : x ≤ hi) : x ∈ cappedCandidates k lo hi P F hints := by
  have hlen : F.toFinset.card = F.length := List.toFinset_card_of_nodup hf
  have hx := h.powers x List.mem_cons_self
  have hlo := h.floor x List.mem_cons_self
  have hpow (hm : x.minFac ∈ F.toFinset) : x ∈ F.flatMap (fun p => powers p lo hi) := by
    obtain ⟨p,e,hp,he,hh⟩ := (isPrimePow_nat_iff x).mp hx
    subst x
    rw [hp.pow_minFac he.ne'] at hm
    exact List.mem_flatMap.mpr ⟨p,List.mem_toFinset.mp hm,powers_complete hp.one_lt hlo hu⟩
  unfold cappedCandidates
  split
  · exact hpow (forced_of_full hsub (by rw [h.length_eq, hlen]; assumption))
  split
  · rcases forced_or_smooth h.balance.symm (fun y hy => h.powers y (List.mem_cons_of_mem _ hy))
      hP hsub (by have := h.length_eq; simp at this; omega) with hm | ⟨hs,he⟩
    · exact List.mem_append_left _ (hpow hm)
    · apply List.mem_append_right
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨x+1,smoothCapped_complete (by omega) (by omega) ?_ ?_,by simp⟩,by simpa⟩
      · intro r hr hd
        by_cases hrF : r ∈ F
        · simp [hrF]
        · have hprime := (Finset.mem_union.mp (hs r hr hd)).resolve_right (by simpa using hrF)
          have hdP := Nat.dvd_of_mem_primeFactors hprime
          simp [hp r hr hdP,hdP,hrF]
      · intro r _
        by_cases hr : r.Prime
        · have : Fact r.Prime := ⟨hr⟩
          split
          next => exact Nat.le_log_of_pow_le hr.one_lt ((Nat.ordProj_le _ (by omega)).trans (by omega))
          next hnot =>
            rw [Nat.factorization_def _ hr]
            exact (padicValNat_dvd_iff_le hP).mp (he r hr (by simpa using hnot) _ pow_padicValNat_dvd)
        · simp only [Nat.factorization_eq_zero_of_not_prime _ hr,Nat.zero_le]
  · simp only [List.mem_range'_1]; exact ⟨hlo,by omega⟩

end OMA.ComponentSearch

/- The first component must leave strictly positive abundance for every nonempty suffix. -/
namespace OMA.ComponentSearch

def OddSeed.raiseFloor (s : OddSeed) (k : ℕ) : OddSeed :=
  {s with lo := if 2≤k then max s.lo (s.Q/(s.P-s.Q)+1) else s.lo}

theorem OddSeed.Real.raiseFloor {s : OddSeed} {k : ℕ} {xs : List ℕ} (h : s.Real k xs) :
    (s.raiseFloor k).Real k xs := by
  refine {h with tail := {h.tail with floor := ?_}}
  intro z hz
  simp only [OddSeed.raiseFloor]
  split
  next hk =>
    apply max_le (h.tail.floor _ hz)
    match xs with
    | [] => simp at hz
    | [x] => have hl := h.tail.length_eq; simp at hl; omega
    | x::y::ys =>
      have hbal : s.Q*(x+1)*((y::ys).map (·+1)).prod = s.P*x*(y::ys).prod := by
        simpa only [List.map_cons,List.prod_cons,Nat.mul_assoc] using h.tail.balance
      have hh := Nat.mul_lt_mul_of_pos_left (strict_gain y ys) (Nat.mul_pos h.positive (Nat.succ_pos x))
      rw [hbal] at hh
      have hgain := Nat.lt_of_mul_lt_mul_right hh
      have hlt := below_target h.tail h.positive
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlt.le
      have hineq : s.Q < (s.P-s.Q)*x := by
        rw [hd,Nat.add_sub_cancel_left]
        rw [hd] at hgain
        nlinarith
      have hgt := (Nat.div_lt_iff_lt_mul (by omega : 0<s.P-s.Q)).mpr (hineq.trans_eq (Nat.mul_comm _ _))
      obtain rfl|hm := List.mem_cons.mp hz
      · omega
      · exact (Nat.succ_le_of_lt hgt).trans ((List.pairwise_cons.mp h.tail.ordered).1 _ hm).le
  next => exact h.tail.floor _ hz

end OMA.ComponentSearch

/- Candidate bounds for odd suffixes, including an endpoint search when no seed prime is available. -/
namespace OMA.ComponentSearch

def OddSeed.sharpChoices (s : OddSeed) (k cutoffHint scanLimit : ℕ) (F : List ℕ) : Option (List ℕ) :=
  if k=1 then some [s.Q/(s.P-s.Q)]
  else if k=2 && (!F.isEmpty || s.Q==1) then twoKnown s.P s.Q F
  else
    let top := upper k s.P s.Q + 1
    let u := if cutoffHint=0 then bisect (fun U => s.cut k U F) (top.log2+1) s.lo top else cutoffHint
    if s.cut k u F && (k ≤ F.length+1 || u-s.lo ≤ scanLimit) then
      some (cappedCandidates k s.lo (u-1) s.P F s.used)
    else none

theorem OddSeed.Real.sharpChoices_complete {s : OddSeed} {k guess scanLimit x : ℕ} {ys F opts : List ℕ}
    (h : s.Real k (x::ys)) (hp : primeList F) (hs : F.toFinset ⊆ bases (x::ys)) (hn : F.Nodup)
    (hw : s.sharpChoices k guess scanLimit F = some opts) : x ∈ opts := by
  have hlt := below_target h.tail h.positive
  unfold OddSeed.sharpChoices at hw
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
      change (if s.cut k u F && (k ≤ F.length+1 || u-s.lo ≤ scanLimit) then
        some (cappedCandidates k s.lo (u-1) s.P F s.used) else none) = some opts at hw
      split at hw
      next hh =>
        rw [← Option.some.inj hw]
        apply cappedCandidates_complete h.tail hn hs (by omega) h.numerator
        obtain ⟨hh,_⟩ := Bool.and_eq_true_iff.mp hh
        suffices x<u by omega
        by_contra! hxu
        have hy (y : ℕ) (hy : y∈x::ys) : u≤y := by
          rcases List.mem_cons.mp hy with rfl|hm
          · exact hxu
          · exact hxu.trans ((List.pairwise_cons.mp h.tail.ordered).1 _ hm).le
        simp [h.cut_false (by omega) hs hy] at hh
      next => contradiction

end OMA.ComponentSearch

/- The recursive solver uses capped successor generation and raises the minimum candidate via the residual ratio. -/
namespace OMA.ComponentSearch
def sharpFixedSearch (guess : ℕ → OddSeed → ℕ) (scanLimit : ℕ) :
    ℕ → OddSeed → List ℕ → ℕ → Bool
  | 0, s, _, target => s.P != s.Q || target == 1
  | k+1, original, hints, target =>
    let s := original.raiseFloor (k+1)
    if s.trivialReject (k+1) then true
    else if blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) then true
    else
      let ext := hints
      let F := forcedHints s.Q ext
      if decide (k+1 < F.length) || s.cut (k+1) s.lo F then true
      else match s.sharpChoices (k+1) (guess (k+1) s) scanLimit F with
        | none => false
        | some opts => opts.all fun x =>
          if fastUsable 0 s.lo s.used x then
            sharpFixedSearch guess scanLimit k (s.child x) ((x+1).primeFactorsList++ext) (targetAfter target x)
          else true

theorem sharpFixedSearch_sound {guess : ℕ → OddSeed → ℕ} {limit k target : ℕ} {hints xs : List ℕ}
    {s : OddSeed} (h : s.Real k xs) (hh : primeList hints) (hne : xs.prod ≠ target) :
    sharpFixedSearch guess limit k s hints target = false := by
  induction k generalizing s xs hints target with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp h.tail.length_eq
    subst xs
    have he : s.Q = s.P := by simpa using h.tail.balance
    simp [sharpFixedSearch,he,show target≠1 by simpa [eq_comm] using hne]
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs≠[] by
      intro he; have := h.tail.length_eq; simp_all)
    rw [sharpFixedSearch]
    generalize heq : s.raiseFloor (k+1) = t
    have ht : t.Real (k+1) (x::ys) := heq ▸ h.raiseFloor
    clear h heq
    rw [ht.trivialReject_false,blockOverflow_false ht.tail ht.cop]
    simp only [Bool.false_eq_true,reduceIte]
    let ext := hints
    have hext : primeList ext := hh
    let F := forcedHints t.Q ext
    have hF : F.toFinset ⊆ bases (x::ys) := forcedHints_subset ht.tail ht.cop hext
    have hn : F.Nodup := List.nodup_dedup _
    have hfpr : primeList F := by
      intro p hm; exact hext p (List.mem_filter.mp (List.mem_dedup.mp hm)).1
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,ht.tail.length_eq] at hcount
    have hpos := below_target ht.tail ht.positive
    have hcut := ht.cut_false (by omega) hF ht.tail.floor
    change (if decide (k+1 < F.length) || t.cut (k+1) t.lo F then _ else _) = false
    simp only [Nat.not_lt.mpr hcount,decide_false,Bool.false_or,hcut,Bool.false_eq_true,reduceIte]
    split
    next => rfl
    next opts he =>
      apply Bool.eq_false_iff.mpr
      intro ha
      have hx := ht.sharpChoices_complete hfpr hF hn he
      have hx' := List.all_eq_true.mp ha x hx
      obtain ⟨hpp,hlo,hbase⟩ := next_primepow ht.tail
      have huse : fastUsable 0 t.lo t.used x = true := by
        rw [fastUsable_eq ht.primes]
        exact decide_eq_true ⟨hlo,hpp,hbase,by simp⟩
      simp only [huse,reduceIte] at hx'
      have hpri : primeList ((x+1).primeFactorsList++ext) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact Nat.prime_of_mem_primeFactorsList hm
        · exact hext p hm
      have hys : 0<ys.prod := List.prod_pos (fun y hy => (ht.child.tail.powers _ hy).one_lt.trans' (by decide))
      have hrec := ih ht.child hpri (targetAfter_ne hys hne)
      exact Bool.noConfusion (hx'.symm.trans hrec)


end OMA.ComponentSearch

namespace OMA.ComponentSearch

def sharpFixedDecision (a k : ℕ) : Bool :=
  sharpFixedSearch (fun _ _ => 0) 100000 k (fixedStart a) (2^a+1).primeFactorsList 0

private theorem later_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hc := FixedDyadic.at_least_two hn
  have hb := OddUnitaryComponents.bases_of_balance (k:=n.primeFactors.card-1) hn.2.ne'
    (by omega) (by omega) (OddUnitaryComponents.upy_formula n hn)
  exact Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne' |>.mpr hb.exp_pos

theorem fixed_a_witness {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=a)
    : ∃ k ≤ a+1, ∃ xs, (fixedStart a).Real k xs ∧ xs.prod ≠ 0 := by
  let b:=(n.primeFactors.erase 2).card
  let z:=2^a
  have htwo : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,later_even hn,hn.2.ne'⟩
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
  have hbound := lower_bound_two hn (b:=b) rfl
  exact ⟨b, by omega, xs, hreal, hpos.ne'⟩

theorem fixed_a_exclusion_from_sharp {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (checks : ∀ k ≤ a+1, sharpFixedDecision a k = true) : False := by
  obtain ⟨k, hk, xs, h, hne⟩ := fixed_a_witness hn ha
  have hbad : sharpFixedDecision a k = false :=
    sharpFixedSearch_sound h (fun _ hm => Nat.prime_of_mem_primeFactorsList hm) hne
  exact Bool.noConfusion ((checks k hk).symm.trans hbad)

end OMA.ComponentSearch

/- Fixed-exponent concentration and successor bounds. CurioSAI Lab, Codex gpt-6.2-sol. -/

/- Generic concentration bounds from the team's ten-component development. All intermediate statements are kernel replayed against the common suffix interface. -/

namespace OMA.ComponentSearch
open Finset

def optional (L : List ℕ) (F : Finset ℕ) := L.filter (fun x => x.minFac ∉ F)

theorem optional_bases (L : List ℕ) (F : Finset ℕ) : bases (optional L F) = bases L \ F := by
  ext p
  simp only [bases,optional,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,mem_sdiff]
  constructor
  · rintro ⟨x,⟨hx,hxF⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hxF⟩
  · rintro ⟨⟨x,hx,rfl⟩,hF⟩
    exact ⟨x,⟨hx,hF⟩,rfl⟩

theorem optional_length {L : List ℕ} {F : Finset ℕ} (hF : F ⊆ bases L)
    (hn : (L.map Nat.minFac).Nodup) : (optional L F).length = L.length-F.card := by
  have hs : (optional L F).Sublist L := List.filter_sublist
  have ho := hn.sublist (hs.map Nat.minFac)
  have h1 : (bases (optional L F)).card=(optional L F).length := by simpa [bases] using List.toFinset_card_of_nodup ho
  have h2 : (bases L).card=L.length := by simpa [bases] using List.toFinset_card_of_nodup hn
  rw [←h1,optional_bases,Finset.card_sdiff_of_subset hF,h2]

theorem optional_dvd {D : ℕ} {F : Finset ℕ} (L : List ℕ)
    (hc : D.Coprime (∏ p ∈ F,p)) (hd : D∣L.prod) (hp : ∀ x∈L,IsPrimePow x) :
    D∣(optional L F).prod := by
  let forced := L.filter (fun x => x.minFac ∈ F)
  have hf : D.Coprime forced.prod := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro x hx
    have ⟨hxL,hbase⟩ := List.mem_filter.mp hx
    have hdv : x.minFac∣∏ p ∈ F,p := Finset.dvd_prod_of_mem id (of_decide_eq_true hbase)
    have hcop := Nat.Coprime.of_dvd_right hdv hc
    obtain ⟨p,e,hp',he,rfl⟩ := (isPrimePow_nat_iff x).mp (hp x hxL)
    rw [hp'.pow_minFac he.ne'] at hcop
    exact hcop.pow_right e
  have eq : forced.prod*(optional L F).prod=L.prod := by
    simpa [forced,optional] using List.prod_map_filter_mul_prod_map_filter_not (fun x : ℕ => x.minFac ∈ F) id L
  apply hf.dvd_of_dvd_mul_left
  rwa [eq]

private theorem product_at_most (u : ℕ) (L : List ℕ) (h : ∀ x∈L,x≤u) :
    L.prod≤u^L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem exists_large_optional {k lo P Q D u : ℕ} {L used : List ℕ} {F : Finset ℕ}
    (h : Tail k lo P Q used L) (hcop : Q.Coprime P) (hF : F ⊆ bases L)
    (hc : D.Coprime (∏ p ∈ F,p)) (hd : D∣Q) (hcut : u^(k-F.card)<D) :
    ∃ x∈L, x.minFac ∉ F ∧ u<x := by
  have hQ : Q∣L.prod := hcop.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
  have hdv := optional_dvd L hc (hd.trans hQ) h.powers
  have hlen := optional_length hF (List.nodup_append.mp h.distinct).2.1
  by_contra! hn
  have hcap := product_at_most u (optional L F) (fun x hx => by
    obtain ⟨hx',hh⟩ := List.mem_filter.mp hx
    exact hn x hx' (of_decide_eq_true hh))
  have hpos : 0<(optional L F).prod := List.prod_pos fun x hx =>
    (h.powers x (List.mem_filter.mp hx).1).one_lt.trans' (by decide)
  rw [hlen,h.length_eq] at hcap
  have := Nat.le_of_dvd hpos hdv
  omega

end OMA.ComponentSearch


namespace OMA.ComponentSearch
open Finset

theorem Tail.optional_bound {k lo P Q B : ℕ} {L used : List ℕ} (h : Tail k lo P Q used L)
    (F : Finset ℕ) (w : ℕ → ℕ) (hF : F ⊆ bases L)
    (hw : ∀ x∈L, x.minFac∈F → w x.minFac ≤ x)
    (hlarge : ∃ x∈L, x.minFac∉F ∧ B≤x) :
    P * lo^(k-(F.card+1)) * (B*(∏ p ∈ F,w p)) ≤
      Q * (lo+1)^(k-(F.card+1)) * ((B+1)*(∏ p ∈ F,(w p+1))) := by
  obtain ⟨x,hx,hout,hB⟩ := hlarge
  let b:=x.minFac
  let w' (p : ℕ) := if p=b then B else w p
  have hb : b∈bases L := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hi : insert b F ⊆ bases L := Finset.insert_subset hb hF
  have hn := (List.nodup_append.mp h.distinct).2.1
  have H := h.forced_bound (insert b F) w' hi (fun z hz hzF => by
    by_cases he : z.minFac=b
    · have hz' : z=x := List.inj_on_of_nodup_map hn hz hx he
      simpa [w',he,hz',b] using hB
    · have hm : z.minFac∈F := (Finset.mem_insert.mp hzF).resolve_left he
      simpa [w',he] using hw z hz hm)
  have hbase : b∉F := hout
  rw [Finset.card_insert_of_notMem hbase,Finset.prod_insert hbase,Finset.prod_insert hbase] at H
  have h1 : (∏ p ∈ F,w' p)=(∏ p ∈ F,w p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hne : p≠b := by rintro rfl; contradiction
    simp [w',hne]
  have h2 : (∏ p ∈ F,(w' p+1))=(∏ p ∈ F,(w p+1)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hne : p≠b := by rintro rfl; contradiction
    simp [w',hne]
  simpa [h1,h2,w'] using H

end OMA.ComponentSearch


namespace OMA.ComponentSearch

theorem pow_floor_le_prod {u : ℕ} (L : List ℕ) (hu : ∀x∈L,u≤x) : u^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (hu x (by simp)) (ih fun y hy => hu y (by simp [hy]))

theorem concentrated_products {u : ℕ} (x : ℕ) (xs : List ℕ) (hu : ∀y∈x::xs,u≤y) :
    ((x::xs).map (·+1)).prod * u^xs.length ≤
    (u+1)^xs.length * ((x::xs).prod + u^xs.length) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    let V := (y::ys).prod
    let B := u^ys.length
    let A := (u+1)^ys.length
    have hy : ∀z∈y::ys,u≤z := fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hx := hu x (by simp)
    have hv : u*B ≤ V := by simpa [V,B,pow_succ'] using pow_floor_le_prod (y::ys) hy
    have hpair : (x+1)*u*(V+B) ≤ (u+1)*(x*V+u*B) := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hv
      rw [ha,hb]
      nlinarith only [Nat.zero_le (a*b)]
    have hi := Nat.mul_le_mul_left ((x+1)*u) (ih y hy)
    have hh := Nat.mul_le_mul_left A hpair
    change (x+1)*((y::ys).map (·+1)).prod*u^((y::ys).length) ≤
      (u+1)^((y::ys).length)*(x*V+u^((y::ys).length))
    simp only [List.length_cons,pow_succ']
    change (x+1)*((y::ys).map (·+1)).prod*(u*B) ≤ ((u+1)*A)*(x*V+u*B)
    change (x+1)*u*(((y::ys).map (·+1)).prod*B) ≤ (x+1)*u*(A*(V+B)) at hi
    calc
      _ = (x+1)*u*(((y::ys).map (·+1)).prod*B) := by ring
      _ ≤ (x+1)*u*(A*(V+B)) := hi
      _ = A*((x+1)*u*(V+B)) := by ring
      _ ≤ A*((u+1)*(x*V+u*B)) := hh
      _ = _ := by ring

end OMA.ComponentSearch


namespace OMA.ComponentSearch
open Finset

def selected (L : List ℕ) (F : Finset ℕ) := L.filter fun x => x.minFac ∈ F

theorem bases_selected {L : List ℕ} {F : Finset ℕ} (hF : F⊆bases L) :
    bases (selected L F)=F := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro hp
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hF hp))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true (he ▸ hp)⟩,he⟩)

theorem Tail.optional_balance {k lo P Q : ℕ} {L used : List ℕ} (h : Tail k lo P Q used L)
    (F : Finset ℕ) (w : ℕ → ℕ) (hF : F ⊆ bases L)
    (hw : ∀ x∈L,x.minFac∈F → w x.minFac≤x) :
    (P*(∏p∈F,w p))*(optional L F).prod ≤
    (Q*(∏p∈F,(w p+1)))*((optional L F).map (·+1)).prod := by
  let S := selected L F
  let O := optional L F
  have hb : bases S = F := bases_selected hF
  have hs : S.Sublist L := List.filter_sublist
  have hn := (List.nodup_append.mp h.distinct).2.1.sublist (hs.map Nat.minFac)
  have hl : S.length=F.card := by
    rw [←hb]
    simpa [bases] using (List.toFinset_card_of_nodup hn).symm
  have hwg := weightedRatio (lo:=1) w S F hb.ge hn
    (fun x hx => (h.powers x (hs.subset hx)).one_lt.le)
    (fun x hx hxF => hw x (hs.subset hx) hxF)
  rw [hl] at hwg
  simp only [Nat.sub_self,pow_zero,mul_one] at hwg
  have hprod : S.prod*O.prod=L.prod := by
    simpa [S,O,selected,optional] using List.prod_map_filter_mul_prod_map_filter_not (fun x : ℕ => x.minFac∈F) id L
  have hsucc : (S.map (·+1)).prod*(O.map (·+1)).prod=(L.map (·+1)).prod := by
    simpa [S,O,selected,optional] using List.prod_map_filter_mul_prod_map_filter_not (fun x : ℕ => x.minFac∈F) (fun x => x+1) L
  have hsp : 0 < S.prod := List.prod_pos fun x hx => (h.powers x (hs.subset hx)).one_lt.trans' (by decide)
  apply Nat.le_of_mul_le_mul_left _ hsp
  change S.prod*((P*∏p∈F,w p)*O.prod) ≤ S.prod*((Q*∏p∈F,(w p+1))*(O.map (·+1)).prod)
  calc
    _ = (P*L.prod)*(∏p∈F,w p) := by rw [←hprod]; ring
    _ = (Q*(L.map (·+1)).prod)*(∏p∈F,w p) := by rw [←h.balance]
    _ = (Q*(O.map (·+1)).prod)*((S.map (·+1)).prod*(∏p∈F,w p)) := by rw [←hsucc];ring
    _ ≤ (Q*(O.map (·+1)).prod)*(S.prod*(∏p∈F,(w p+1))) := Nat.mul_le_mul_left _ hwg
    _ = _ := by ring

end OMA.ComponentSearch


namespace OMA.ComponentSearch

private theorem transfer_bound {X Y R V Z : ℕ} (hr : R≤V)
    (h : X*V≤Y*V+Z) : X*R≤Y*R+Z := by
  by_cases hh : X≤Y
  · exact (Nat.mul_le_mul_right R hh).trans (Nat.le_add_right _ _)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hr
  rw [hd,Nat.mul_add,Nat.mul_add] at h
  have hh' := Nat.mul_le_mul_right d (Nat.le_of_not_ge hh)
  omega

theorem compressed_bounds {u p q x Vlow Wlow : ℕ} {xs : List ℕ}
    (hfloor : ∀y∈x::xs,u≤y) (hbal : p*(x::xs).prod≤q*((x::xs).map (·+1)).prod)
    (hv : Vlow≤(x::xs).prod) (hw : Wlow≤((x::xs).map (·+1)).prod) :
    p*u^xs.length*Vlow ≤ q*(u+1)^xs.length*(Vlow+u^xs.length) ∧
    p*u^xs.length*Wlow ≤ q*(u+1)^xs.length*Wlow + p*u^xs.length*(u+1)^xs.length := by
  let A := u^xs.length
  let B := (u+1)^xs.length
  let V := (x::xs).prod
  let W := ((x::xs).map (·+1)).prod
  have hc : W*A ≤ B*(V+A) := concentrated_products x xs hfloor
  change p*V≤q*W at hbal
  change Vlow≤V at hv
  change Wlow≤W at hw
  change p*A*Vlow≤q*B*(Vlow+A) ∧ p*A*Wlow≤q*B*Wlow+p*A*B
  constructor
  · rw [Nat.mul_add]
    apply transfer_bound hv
    calc
      p*A*V = A*(p*V) := by ring
      _ ≤ A*(q*W) := Nat.mul_le_mul_left _ hbal
      _ = q*(W*A) := by ring
      _ ≤ q*(B*(V+A)) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  · apply transfer_bound hw
    calc
      p*A*W = p*(W*A) := by ring
      _ ≤ p*(B*(V+A)) := Nat.mul_le_mul_left _ hc
      _ = B*(p*V)+p*A*B := by ring
      _ ≤ B*(q*W)+p*A*B := Nat.add_le_add_right (Nat.mul_le_mul_left _ hbal) _
      _ = _ := by ring

end OMA.ComponentSearch


namespace OMA.ComponentSearch
open Finset

theorem Tail.optional_two_power {k lo P Q A : ℕ} {L used : List ℕ} (h : Tail k lo P Q used L)
    (hp : P≠0) (hq : Q≠0) (hu : ∀x∈L,x.minFac=2 → 2^A≤x)
    {F : Finset ℕ} (hF : F⊆bases L) :
    2^(padicValNat 2 P + (if 2∈used then 0 else A) -
      (padicValNat 2 Q+∑p∈F,baseCost p)) ≤ ((optional L F).map (·+1)).prod := by
  let S := selected L F
  let O := optional L F
  have hb : bases S=F := bases_selected hF
  have hs : S.Sublist L := List.filter_sublist
  have hn := (List.nodup_append.mp h.distinct).2.1.sublist (hs.map Nat.minFac)
  have hupp := sum_budget_upper (fun x hx => h.powers x (hs.subset hx)) hn hb.ge (t:=0) (by
    intro x hx hout
    exact (hout (of_decide_eq_true (List.mem_filter.mp hx).2)).elim)
  simp only [Nat.mul_zero,zero_add] at hupp
  have he := tail_even_input h hp hq hu
  have hsum : (S.map succCost).sum+(O.map succCost).sum=(L.map succCost).sum := by
    simpa [S,O,selected,optional] using List.sum_map_filter_add_sum_map_filter_not (fun x : ℕ => x.minFac∈F) succCost L
  rw [←hsum] at he
  have hh : padicValNat 2 P+(if 2∈used then 0 else A)-(padicValNat 2 Q+∑p∈F,baseCost p)
      ≤ (O.map succCost).sum := by omega
  rw [←sum_succCosts] at hh
  have hpos : 0 < (O.map (·+1)).prod := List.prod_pos (by
    intro y hy; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy; omega)
  exact (Nat.pow_le_pow_right (n:=2) (by decide) hh).trans
    (Nat.le_of_dvd hpos (pow_padicValNat_dvd (p:=2) (n:=(O.map (·+1)).prod)))

end OMA.ComponentSearch


namespace OMA.ComponentSearch
open Finset

def residualHint (Q : ℕ) (S : Finset ℕ) := Q / ∏p∈S,p^(padicValNat p Q)

def concentrationCut (k U P Q A : ℕ) (used F : List ℕ) : Bool :=
  let S:=F.toFinset
  let d:=k-S.card
  let R := residualHint Q S
  let V:=max (U^d) (if R∣Q ∧ R.Coprime (∏p∈S,p) then R else 0)
  let E:=padicValNat 2 P+(if 2∈used then 0 else A)-(padicValNat 2 Q+∑p∈S,baseCost p)
  let W:=max ((U+1)^d) (2^E)
  let w:=firstForcedPower U Q (2^A)
  let X:=(P*(∏p∈S,w p))*U^(d-1)
  let Y:=(Q*(∏p∈S,(w p+1)))*(U+1)^(d-1)
  decide (0<d) && (decide (Y*(V+U^(d-1)) < X*V) ||
    decide (Y*W+X*(U+1)^(d-1) < X*W))

theorem concentrationCut_false {k lo P Q A U : ℕ} {used L F : List ℕ}
    (h : Tail k lo P Q used L) (hp : P≠0) (hq : Q≠0) (hc : Q.Coprime P)
    (h2 : ∀x∈L,x.minFac=2 → 2^A≤x) (hs : F.toFinset ⊆ bases L)
    (hu : ∀x∈L,U≤x) : concentrationCut k U P Q A used F=false := by
  let S:=F.toFinset
  let O:=optional L S
  let d:=k-S.card
  let R:=residualHint Q S
  let E:=padicValNat 2 P+(if 2∈used then 0 else A)-(padicValNat 2 Q+∑p∈S,baseCost p)
  let w:=firstForcedPower U Q (2^A)
  have hl : O.length=d := (optional_length hs (List.nodup_append.mp h.distinct).2.1).trans
    (by rw [h.length_eq])
  have hf {x} (hx : x∈O) := hu x (List.mem_filter.mp hx).1
  have hV : max (U^d) (if R∣Q ∧ R.Coprime (∏p∈S,p) then R else 0) ≤ O.prod := by
    apply max_le
    · rw [←hl];exact pow_floor_le_prod O (fun _ => hf)
    · split
      next hr =>
        have hd := optional_dvd L hr.2 (hr.1.trans (hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _))) h.powers
        exact Nat.le_of_dvd (List.prod_pos fun x hx => (h.powers x (List.mem_filter.mp hx).1).one_lt.trans' (by decide)) hd
      next => exact Nat.zero_le _
  have hW : max ((U+1)^d) (2^E) ≤ (O.map (·+1)).prod := by
    apply max_le
    · rw [←hl,←List.length_map (f:=fun x : ℕ => x+1) (as:=O)]
      apply pow_floor_le_prod
      intro y hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact Nat.add_le_add_right (hf hx) _
    · exact h.optional_two_power hp hq h2 hs
  have ht : Tail k U P Q used L := {h with floor:=hu}
  have hm := ht.optional_balance S w hs (fun x hx _ => forcedWeight_le ht hc h2 hx rfl)
  apply Bool.eq_false_iff.mpr
  intro ho
  unfold concentrationCut at ho
  dsimp only at ho
  have ⟨hd,hn⟩ := Bool.and_eq_true_iff.mp ho
  have hd' : 0<d := of_decide_eq_true hd
  obtain ⟨x,xs,he⟩ := List.exists_cons_of_ne_nil (show O≠[] by intro e;rw [e] at hl;simp at hl;omega)
  change (P*∏p∈S,w p)*O.prod≤(Q*∏p∈S,(w p+1))*(O.map (·+1)).prod at hm
  have hlen : d-1=xs.length := by rw [←hl,he];simp
  have hfloor : ∀y∈x::xs,U≤y := fun y hy => hf (he ▸ hy)
  rw [he] at hm hV hW
  have ⟨hv,hw⟩ := compressed_bounds hfloor hm hV hW
  rw [←hlen] at hv hw
  rcases Bool.or_eq_true_iff.mp hn with hbad|hbad
  · exact (not_lt_of_ge hv) (of_decide_eq_true hbad)
  · exact (not_lt_of_ge hw) (of_decide_eq_true hbad)

end OMA.ComponentSearch

/- The two-adic valuation budget sometimes forces a large prime base itself, independently
of the exponent of its component. -/
namespace OMA.ComponentSearch
open Finset

theorem exists_optional_base_capacity {k lo P Q A t : ℕ} {used xs : List ℕ} {F : Finset ℕ}
    (h : Tail k lo P Q used xs) (hp : P≠0) (hq : Q≠0)
    (hu : ∀ x ∈ xs, x.minFac=2 → 2^A ≤ x) (hs : F ⊆ bases xs)
    (hind : padicValNat 2 Q + ((k-F.card)*(t-1) + ∑ p∈F,baseCost p) <
      padicValNat 2 P + (if 2∈used then 0 else A)) :
    ∃ x ∈ xs, x.minFac ∉ F ∧ 2^t ≤ x.minFac+1 := by
  by_contra! hall
  have he := tail_even_input h hp hq hu
  have hb := sum_budget_upper h.powers (List.nodup_append.mp h.distinct).2.1 hs (t:=t-1) (by
    intro x hx hF
    have hsuc := succCost_le_baseCost (h.powers x hx)
    have hb : baseCost x.minFac ≤ padicValNat 2 (x.minFac+1) := by
      unfold baseCost
      split
      next => exact Nat.zero_le _
      next => exact Nat.le_refl _
    have hpow := Nat.le_of_dvd (Nat.succ_pos x.minFac) (pow_padicValNat_dvd (p:=2) (n:=x.minFac+1))
    have hl := hall x hx hF
    by_contra! hbig
    have := Nat.pow_le_pow_right (by decide : 0<2) (show t≤padicValNat 2 (x.minFac+1) by omega)
    omega)
  rw [h.length_eq] at hb
  omega

def hasHugeBase (k hi P Q : ℕ) (F : List ℕ) : Bool :=
  let t := (hi+2).log2+1
  decide (padicValNat 2 Q + ((k-F.toFinset.card)*(t-1)+∑ p∈F.toFinset,baseCost p) < padicValNat 2 P)

theorem hugeBase_sound {k lo hi P Q : ℕ} {used xs F : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P≠0) (hq : Q≠0) (hF : F.toFinset ⊆ bases xs)
    (hh : hasHugeBase k hi P Q F=true) :
    ∃ q ∈ bases xs, q∉F.toFinset ∧ hi+1<q := by
  have h2 (x : ℕ) (hx : x∈xs) (_ : x.minFac=2) : 2^0≤x := by
    have := (h.powers _ hx).one_lt;omega
  have hind : padicValNat 2 Q + ((k-F.toFinset.card)*(((hi+2).log2+1)-1)+∑p∈F.toFinset,baseCost p) <
      padicValNat 2 P + (if 2∈used then 0 else 0) := by simpa [hasHugeBase] using hh
  obtain ⟨x,hx,hout,hbig⟩ := exists_optional_base_capacity h hp hq h2 hF hind
  have hlg : hi+2<2^((hi+2).log2+1) := by
    by_contra! hh
    have := (Nat.le_log2 (by omega : hi+2≠0)).mpr hh
    omega
  exact ⟨x.minFac,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),hout,by omega⟩

end OMA.ComponentSearch

/- A certified collection of extra mandatory bases exceeding the whole candidate interval
cannot divide the next component or its successor. -/
namespace OMA.ComponentSearch
open OMA.UnitarySearch Finset

theorem ghostCandidates_complete {k lo hi P Q x : ℕ} {F hints used xs : List ℕ} {ghosts : Finset ℕ}
    (h : Tail k lo P Q used (x::xs)) (hsub : F.toFinset ∪ ghosts ⊆ bases (x::xs))
    (hbig : ∀p∈ghosts,hi+1<p) (hslots : k≤(F.toFinset∪ghosts).card+1)
    (hP : P ≠ 0) (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints)
    (hu : x ≤ hi) : x ∈ cappedCandidates (F.length+1) lo hi P F hints := by
  have hx := h.powers x List.mem_cons_self
  have hlo := h.floor x List.mem_cons_self
  have hpow (hm : x.minFac∈F) : x ∈ F.flatMap (fun p => powers p lo hi) := by
    obtain ⟨p,e,hpr,he,rfl⟩ := (isPrimePow_nat_iff x).mp hx
    rw [hpr.pow_minFac he.ne'] at hm
    exact List.mem_flatMap.mpr ⟨p,hm,powers_complete hpr.one_lt hlo hu⟩
  have hg (p : ℕ) (hd : p∣x+1) : p ∉ ghosts := by
    intro hh
    have := hbig p hh
    have := Nat.le_of_dvd (Nat.succ_pos x) hd
    omega
  unfold cappedCandidates
  simp only [not_le.mpr (Nat.lt_succ_self _),reduceIte,le_refl]
  rcases forced_or_smooth h.balance.symm (fun y hy => h.powers y (List.mem_cons_of_mem _ hy))
    hP hsub (by have := h.length_eq; simp at this;omega) with hm|⟨hs,he⟩
  · rcases Finset.mem_union.mp hm with hf|hg
    · exact List.mem_append_left _ (hpow (List.mem_toFinset.mp hf))
    · have := hbig _ hg
      have := Nat.minFac_le (show 0<x by have := hx.one_lt;omega)
      omega
  · apply List.mem_append_right
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨x+1,smoothCapped_complete (by omega) (by omega) ?_ ?_,by simp⟩,by simpa⟩
    · intro p hpr hd
      by_cases hpf : p∈F
      · simp [hpf]
      · have hh := hs p hpr hd
        have hno : p∉F.toFinset∪ghosts := by simp [hpf,hg p hd]
        have hprime := (Finset.mem_union.mp hh).resolve_right hno
        have hdP := Nat.dvd_of_mem_primeFactors hprime
        simp [hp p hpr hdP,hdP,hpf]
    · intro p _
      by_cases hpr : p.Prime
      · have hfact : Fact p.Prime := ⟨hpr⟩
        split
        next => exact Nat.le_log_of_pow_le hpr.one_lt ((Nat.ordProj_le _ (by omega)).trans (by omega))
        next hpf =>
          rw [Nat.factorization_def _ hpr]
          apply (padicValNat_dvd_iff_le hP).mp
          by_cases hd : p∣x+1
          · exact he p hpr (by simp [hpf,hg p hd]) _ pow_padicValNat_dvd
          · simp [padicValNat.eq_zero_of_not_dvd hd]
      · simp only [Nat.factorization_eq_zero_of_not_prime _ hpr,Nat.zero_le]

theorem hugeCandidates_complete {k lo hi P Q x : ℕ} {F hints used xs : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hsub : F.toFinset ⊆ bases (x::xs))
    (hP : P≠0) (hQ : Q≠0) (hp : ∀p, p.Prime → p∣P → p∈hints) (hf : F.Nodup)
    (hk : k≤F.length+2) (hh : hasHugeBase k hi P Q F=true) (hu : x≤hi) :
    x ∈ cappedCandidates (F.length+1) lo hi P F hints := by
  obtain ⟨p,hm,hnot,hlarge⟩ := hugeBase_sound h hP hQ hsub hh
  apply ghostCandidates_complete (ghosts:={p}) h (Finset.union_subset hsub (Finset.singleton_subset_iff.mpr hm))
    (by simpa) _ hP hp hu
  rw [Finset.union_singleton,Finset.card_insert_of_notMem hnot,List.toFinset_card_of_nodup hf]
  omega

end OMA.ComponentSearch

namespace OMA.ComponentSearch

def OddSeed.fixedCut (s : OddSeed) (k U : ℕ) (F : List ℕ) : Bool :=
  s.cut k U F || concentrationCut k U s.P s.Q 0 s.used F

theorem OddSeed.Real.fixedCut_false {s : OddSeed} {k U : ℕ} {xs F : List ℕ}
    (h : s.Real k xs) (hp : s.P ≠ 0) (hs : F.toFinset ⊆ bases xs)
    (hu : ∀ y ∈ xs, U ≤ y) : s.fixedCut k U F = false := by
  have hmin (x : ℕ) (hx : x ∈ xs) (_ : x.minFac = 2) : 2^0 ≤ x := by
    have := (h.tail.powers _ hx).one_lt
    omega
  simp only [OddSeed.fixedCut, h.cut_false hp hs hu, Bool.false_or,
    concentrationCut_false h.tail hp h.positive.ne' h.cop hmin hs hu]

end OMA.ComponentSearch

/- Candidate bounds for odd suffixes, including an endpoint search when no seed prime is available. -/
namespace OMA.ComponentSearch

def OddSeed.fixedChoices (s : OddSeed) (k cutoffHint scanLimit : ℕ) (F : List ℕ) : Option (List ℕ) :=
  if k=1 then some [s.Q/(s.P-s.Q)]
  else if k=2 && (!F.isEmpty || s.Q==1) then twoKnown s.P s.Q F
  else
    let top := upper k s.P s.Q + 1
    let u := if cutoffHint=0 then bisect (fun U => s.fixedCut k U F) (top.log2+1) s.lo top else cutoffHint
    let large := decide (k≤F.length+2) && hasHugeBase k (u-1) s.P s.Q F
    let rank := if large then F.length+1 else k
    if s.fixedCut k u F && (k ≤ F.length+1 || large || u-s.lo ≤ scanLimit) then
      some (cappedCandidates rank s.lo (u-1) s.P F s.used)
    else none

theorem OddSeed.Real.fixedChoices_complete {s : OddSeed} {k guess scanLimit x : ℕ} {ys F opts : List ℕ}
    (h : s.Real k (x::ys)) (hp : primeList F) (hs : F.toFinset ⊆ bases (x::ys)) (hn : F.Nodup)
    (hw : s.fixedChoices k guess scanLimit F = some opts) : x ∈ opts := by
  have hlt := below_target h.tail h.positive
  unfold OddSeed.fixedChoices at hw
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
      let u := if guess=0 then bisect (fun U => s.fixedCut k U F) (top.log2+1) s.lo top else guess
      let large := decide (k≤F.length+2) && hasHugeBase k (u-1) s.P s.Q F
      let rank := if large then F.length+1 else k
      change (if s.fixedCut k u F && (k ≤ F.length+1 || large || u-s.lo ≤ scanLimit) then
        some (cappedCandidates rank s.lo (u-1) s.P F s.used) else none) = some opts at hw
      split at hw
      next hh =>
        rw [← Option.some.inj hw]
        obtain ⟨hcut,_⟩ := Bool.and_eq_true_iff.mp hh
        have hu : x<u := by
          by_contra! hxu
          have hy (y : ℕ) (hy : y∈x::ys) : u≤y := by
            rcases List.mem_cons.mp hy with rfl|hm
            · exact hxu
            · exact hxu.trans ((List.pairwise_cons.mp h.tail.ordered).1 _ hm).le
          simp [h.fixedCut_false (by omega) hs hy] at hcut
        unfold rank
        split
        next hl =>
          obtain ⟨hk, hh⟩ := Bool.and_eq_true_iff.mp hl
          exact hugeCandidates_complete h.tail hs (by omega) h.positive.ne' h.numerator hn
            (of_decide_eq_true hk) hh (by omega)
        next => exact cappedCandidates_complete h.tail hn hs (by omega) h.numerator (by omega)
      next => contradiction

end OMA.ComponentSearch

/- The recursive solver uses capped successor generation and raises the minimum candidate via the residual ratio. -/
namespace OMA.ComponentSearch
def budgetFixedSearch (guess : ℕ → OddSeed → ℕ) (scanLimit : ℕ) :
    ℕ → OddSeed → List ℕ → ℕ → Bool
  | 0, s, _, target => s.P != s.Q || target == 1
  | k+1, original, hints, target =>
    let s := original.raiseFloor (k+1)
    if s.trivialReject (k+1) then true
    else if blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) then true
    else
      let ext := hints
      let F := forcedHints s.Q ext
      if decide (k+1 < F.length) || s.fixedCut (k+1) s.lo F then true
      else match s.fixedChoices (k+1) (guess (k+1) s) scanLimit F with
        | none => false
        | some opts => opts.all fun x =>
          if fastUsable 0 s.lo s.used x then
            budgetFixedSearch guess scanLimit k (s.child x) ((x+1).primeFactorsList++ext) (targetAfter target x)
          else true

theorem budgetFixedSearch_sound {guess : ℕ → OddSeed → ℕ} {limit k target : ℕ} {hints xs : List ℕ}
    {s : OddSeed} (h : s.Real k xs) (hh : primeList hints) (hne : xs.prod ≠ target) :
    budgetFixedSearch guess limit k s hints target = false := by
  induction k generalizing s xs hints target with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp h.tail.length_eq
    subst xs
    have he : s.Q = s.P := by simpa using h.tail.balance
    simp [budgetFixedSearch,he,show target≠1 by simpa [eq_comm] using hne]
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs≠[] by
      intro he; have := h.tail.length_eq; simp_all)
    rw [budgetFixedSearch]
    generalize heq : s.raiseFloor (k+1) = t
    have ht : t.Real (k+1) (x::ys) := heq ▸ h.raiseFloor
    clear h heq
    rw [ht.trivialReject_false,blockOverflow_false ht.tail ht.cop]
    simp only [Bool.false_eq_true,reduceIte]
    let ext := hints
    have hext : primeList ext := hh
    let F := forcedHints t.Q ext
    have hF : F.toFinset ⊆ bases (x::ys) := forcedHints_subset ht.tail ht.cop hext
    have hn : F.Nodup := List.nodup_dedup _
    have hfpr : primeList F := by
      intro p hm; exact hext p (List.mem_filter.mp (List.mem_dedup.mp hm)).1
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,ht.tail.length_eq] at hcount
    have hpos := below_target ht.tail ht.positive
    have hcut := ht.fixedCut_false (by omega) hF ht.tail.floor
    change (if decide (k+1 < F.length) || t.fixedCut (k+1) t.lo F then _ else _) = false
    simp only [Nat.not_lt.mpr hcount,decide_false,Bool.false_or,hcut,Bool.false_eq_true,reduceIte]
    split
    next => rfl
    next opts he =>
      apply Bool.eq_false_iff.mpr
      intro ha
      have hx := ht.fixedChoices_complete hfpr hF hn he
      have hx' := List.all_eq_true.mp ha x hx
      obtain ⟨hpp,hlo,hbase⟩ := next_primepow ht.tail
      have huse : fastUsable 0 t.lo t.used x = true := by
        rw [fastUsable_eq ht.primes]
        exact decide_eq_true ⟨hlo,hpp,hbase,by simp⟩
      simp only [huse,reduceIte] at hx'
      have hpri : primeList ((x+1).primeFactorsList++ext) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact Nat.prime_of_mem_primeFactorsList hm
        · exact hext p hm
      have hys : 0<ys.prod := List.prod_pos (fun y hy => (ht.child.tail.powers _ hy).one_lt.trans' (by decide))
      have hrec := ih ht.child hpri (targetAfter_ne hys hne)
      exact Bool.noConfusion (hx'.symm.trans hrec)


end OMA.ComponentSearch

/- A partition of the fixed-exponent search into separately checked pages.
CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

structure FixedPage where
  count : ℕ
  seed : OddSeed
  hints : List ℕ
deriving Repr

def FixedPage.check (limit : ℕ) (page : FixedPage) : Bool :=
  budgetFixedSearch (fun _ _ => 0) limit page.count page.seed page.hints 0

def FixedPage.children (limit : ℕ) : FixedPage → Option (List FixedPage)
  | ⟨0, s, _⟩ => if s.P != s.Q then some [] else none
  | ⟨k+1, original, hints⟩ =>
    let s := original.raiseFloor (k+1)
    if s.trivialReject (k+1) then some []
    else if blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) then some []
    else
      let F := forcedHints s.Q hints
      if decide (k+1 < F.length) || s.fixedCut (k+1) s.lo F then some []
      else ((s.fixedChoices (k+1) 0 limit F).map fun opts =>
        (opts.filter (fastUsable 0 s.lo s.used)).map fun x =>
          ⟨k, s.child x, (x+1).primeFactorsList ++ hints⟩)

theorem FixedPage.check_of_children {page : FixedPage} {limit : ℕ} {pages : List FixedPage}
    (he : page.children limit = some pages)
    (hc : ∀ p ∈ pages, p.check limit = true) : page.check limit = true := by
  rcases page with ⟨k, o, hints⟩
  cases k with
  | zero =>
    simp only [children] at he
    split at he
    next h => simp [check, budgetFixedSearch, h]
    next => contradiction
  | succ k =>
    simp only [children] at he
    let s := o.raiseFloor (k+1)
    let F := forcedHints s.Q hints
    change (if s.trivialReject (k+1) then some []
      else if blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) then some []
      else if decide (k+1 < F.length) || s.fixedCut (k+1) s.lo F then some []
      else _) = some pages at he
    change (if s.trivialReject (k+1) then true
      else if blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) then true
      else if decide (k+1 < F.length) || s.fixedCut (k+1) s.lo F then true
      else _) = true
    by_cases htr : s.trivialReject (k+1) = true
    · simp only [htr, if_pos]
    simp only [htr, Bool.false_eq_true, if_false] at he ⊢
    by_cases hb : blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) = true
    · simp only [hb, if_pos]
    simp only [hb, Bool.false_eq_true, if_false] at he ⊢
    by_cases hc' : (decide (k+1 < F.length) || s.fixedCut (k+1) s.lo F) = true
    · simp only [hc', if_pos]
    simp only [hc', Bool.false_eq_true, if_false] at he ⊢
    change (s.fixedChoices (k+1) 0 limit F).map _ = some pages at he
    cases h : s.fixedChoices (k+1) 0 limit F with
    | none => rw [h] at he; contradiction
    | some opts =>
      rw [h] at he
      simp only [Option.map_some, Option.some.injEq] at he
      apply List.all_eq_true.mpr
      intro x hx
      split
      next hu =>
        have hmem : (⟨k, s.child x, (x+1).primeFactorsList ++ hints⟩ : FixedPage) ∈ pages :=
          he ▸ List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hu⟩, rfl⟩
        have hz : targetAfter 0 x = 0 := by simp [targetAfter]
        simpa only [check, hz] using hc _ hmem
      next => rfl

def fixedPage (a k : ℕ) : FixedPage := ⟨k, fixedStart a, (2^a+1).primeFactorsList⟩

theorem fixed_exclude_of_pages {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (limit : ℕ)
    (hc : ∀ k ≤ a+1, (fixedPage a k).check limit = true) : False := by
  obtain ⟨k, hk, xs, h, hp⟩ := fixed_a_witness hn ha
  have hbad : (fixedPage a k).check limit = false :=
    budgetFixedSearch_sound h (fun _ hm => Nat.prime_of_mem_primeFactorsList hm) hp
  exact Bool.noConfusion ((hc k hk).symm.trans hbad)

end OMA.ComponentSearch

/- Consecutive candidate intervals in the finite fixed-exponent search.
CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

def FixedPage.options (limit : ℕ) (p : FixedPage) : Option (List ℕ) :=
  let s := p.seed.raiseFloor p.count
  s.fixedChoices p.count 0 limit (forcedHints s.Q p.hints)

def FixedPage.checkChild (limit : ℕ) (p : FixedPage) (x : ℕ) : Bool :=
  let s := p.seed.raiseFloor p.count
  if fastUsable 0 s.lo s.used x then
    (⟨p.count-1, s.child x, (x+1).primeFactorsList ++ p.hints⟩ : FixedPage).check limit
  else true

def FixedPage.RangeChecked (limit : ℕ) (p : FixedPage) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x < hi → p.checkChild limit x = true

theorem FixedPage.range_checked {limit lo hi : ℕ} {p : FixedPage}
    (h : (List.range' lo (hi-lo)).all (p.checkChild limit) = true) :
    p.RangeChecked limit lo hi := by
  intro x hl hh
  exact List.all_eq_true.mp h x (List.mem_range'_1.mpr ⟨hl, by omega⟩)

theorem FixedPage.range_join {limit lo m hi : ℕ} {p : FixedPage}
    (h : p.RangeChecked limit lo m) (h' : p.RangeChecked limit m hi) :
    p.RangeChecked limit lo hi := by
  intro x hl hh
  by_cases hx : x < m
  · exact h x hl hx
  · exact h' x (by omega) hh

theorem FixedPage.range_single {limit x : ℕ} {p : FixedPage}
    (h : p.checkChild limit x = true) : p.RangeChecked limit x (x+1) := by
  intro y hl hh
  have hy : y=x := by omega
  exact hy ▸ h

theorem FixedPage.check_of_range {p : FixedPage} {limit lo hi : ℕ}
    (hk : p.count ≠ 0) (he : p.options limit = some (List.range' lo (hi-lo)))
    (hc : p.RangeChecked limit lo hi) : p.check limit = true := by
  rcases p with ⟨k, o, hints⟩
  cases k with
  | zero => contradiction
  | succ k =>
    let s := o.raiseFloor (k+1)
    let F := forcedHints s.Q hints
    change s.fixedChoices (k+1) 0 limit F = some _ at he
    change (if s.trivialReject (k+1) then true
      else if blockOverflow (k+1) s.Q (candidateBlocks s.Q hints) then true
      else if decide (k+1 < F.length) || s.fixedCut (k+1) s.lo F then true
      else match s.fixedChoices (k+1) 0 limit F with
        | none => false
        | some opts => opts.all fun x =>
          if fastUsable 0 s.lo s.used x then
            budgetFixedSearch (fun _ _ => 0) limit k (s.child x)
              ((x+1).primeFactorsList++hints) (targetAfter 0 x)
          else true) = true
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [he]
          apply List.all_eq_true.mpr
          intro x hx
          obtain ⟨hl, hh⟩ := List.mem_range'_1.mp hx
          have hh' : x < hi := by omega
          have h := hc x hl hh'
          change (if fastUsable 0 s.lo s.used x then
            (⟨k, s.child x, (x+1).primeFactorsList ++ hints⟩ : FixedPage).check limit
            else true) = true at h
          have hz : targetAfter 0 x = 0 := by simp [targetAfter]
          simpa only [check, hz] using h

end OMA.ComponentSearch

/- Verify computed interval parameters without reducing the materialized lists.
CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch
deriving instance DecidableEq for OddSeed, FixedPage

def FixedPage.rangeInfo (limit : ℕ) (p : FixedPage) : Option (ℕ × ℕ) :=
  let k := p.count
  let s := p.seed.raiseFloor k
  let F := forcedHints s.Q p.hints
  if k=1 then none
  else if k=2 && (!F.isEmpty || s.Q==1) then none
  else
    let top := upper k s.P s.Q + 1
    let u := bisect (fun U => s.fixedCut k U F) (top.log2+1) s.lo top
    let large := decide (k≤F.length+2) && hasHugeBase k (u-1) s.P s.Q F
    let rank := if large then F.length+1 else k
    if s.fixedCut k u F && (k≤F.length+1 || large || u-s.lo≤limit) then
      if rank ≤ F.length+1 then none
      else some (s.lo, (u-1)+1-s.lo)
    else none

theorem FixedPage.options_of_rangeInfo {p : FixedPage} {limit lo length : ℕ}
    (h : p.rangeInfo limit = some (lo,length)) : p.options limit = some (List.range' lo length) := by
  let k := p.count
  let s := p.seed.raiseFloor k
  let F := forcedHints s.Q p.hints
  let top := upper k s.P s.Q + 1
  let u := bisect (fun U => s.fixedCut k U F) (top.log2+1) s.lo top
  let large := decide (k≤F.length+2) && hasHugeBase k (u-1) s.P s.Q F
  let rank := if large then F.length+1 else k
  change (if k=1 then none
    else if k=2 && (!F.isEmpty || s.Q==1) then none
    else if s.fixedCut k u F && (k≤F.length+1 || large || u-s.lo≤limit) then
      if rank≤F.length+1 then none else some (s.lo,(u-1)+1-s.lo)
    else none) = some (lo,length) at h
  change (if k=1 then some [s.Q/(s.P-s.Q)]
    else if k=2 && (!F.isEmpty || s.Q==1) then twoKnown s.P s.Q F
    else if s.fixedCut k u F && (k≤F.length+1 || large || u-s.lo≤limit) then
      some (cappedCandidates rank s.lo (u-1) s.P F s.used)
    else none) = some (List.range' lo length)
  by_cases hk : k=1
  · simp [hk] at h
  simp only [if_neg hk] at h ⊢
  by_cases htwo : (decide (k=2) && (!F.isEmpty || s.Q==1)) = true
  · simp [htwo] at h
  simp only [htwo, Bool.false_eq_true, if_false] at h ⊢
  by_cases hgood : (s.fixedCut k u F && (k≤F.length+1 || large || u-s.lo≤limit)) = true
  · simp only [hgood, if_pos] at h ⊢
    by_cases hr : rank≤F.length+1
    · simp [hr] at h
    have hr' : ¬rank≤F.length := by omega
    simp only [if_neg hr, Option.some.injEq, Prod.mk.injEq] at h
    simp only [cappedCandidates, if_neg hr, if_neg hr']
    rw [h.2, h.1]
  · simp only [hgood, Bool.false_eq_true, if_false] at h
    contradiction

def FixedPage.childAt (p : FixedPage) (x : ℕ) : FixedPage :=
  ⟨p.count-1, (p.seed.raiseFloor p.count).child x, (x+1).primeFactorsList++p.hints⟩

theorem FixedPage.range_of_childAt {p child : FixedPage} {limit x : ℕ}
    (he : p.childAt x = child) (hc : child.check limit = true) :
    p.RangeChecked limit x (x+1) := by
  apply FixedPage.range_single
  change (if fastUsable 0 (p.seed.raiseFloor p.count).lo (p.seed.raiseFloor p.count).used x then
      (p.childAt x).check limit else true) = true
  rw [he, hc]
  split <;> rfl

end OMA.ComponentSearch

/- Enumerated fixed-exponent pages with independently checked child lists.
CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

theorem page_14_11_0_0_0_0 : (⟨7, ⟨12, 9856, 9831, [2, 3, 5, 7, 11]⟩, [2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

def state_14_11_0_0_0_1_0 : FixedPage := ⟨6, ⟨68, 55744, 55709, [2, 3, 5, 7, 13, 67]⟩, [2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_11_0_0_0_1_0_1592 : state_14_11_0_0_0_1_0.RangeChecked 100000 1592 1681 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_11_0_0_0_1_0_13 : FixedPage := ⟨5, ⟨1682, 46852832, 46851269, [2, 3, 5, 7, 13, 67, 41]⟩, [2, 29, 29, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_11_0_0_0_1_0_13_29976 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 29976 31776 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_31776 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 31776 33576 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_33576 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 33576 35376 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_35376 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 35376 37176 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_37176 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 37176 38976 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_38976 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 38976 40776 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_40776 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 40776 42576 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_42576 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 42576 44376 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_44376 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 44376 46176 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_46176 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 46176 47976 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_47976 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 47976 49776 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_49776 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 49776 51576 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_51576 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 51576 53376 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_53376 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 53376 55176 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_55176 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 55176 56976 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_56976 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 56976 58776 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_58776 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 58776 60576 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_60576 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 60576 62376 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_62376 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 62376 64176 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_64176 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 64176 65976 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_65976 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 65976 67776 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_67776 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 67776 69576 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_69576 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 69576 71376 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_71376 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 71376 73176 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_73176 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 73176 74976 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_74976 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 74976 76776 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_76776 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 76776 78576 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_78576 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 78576 80376 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_80376 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 80376 82176 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_13_82176 : state_14_11_0_0_0_1_0_13.RangeChecked 100000 82176 83522 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_11_0_0_0_1_0_13 : state_14_11_0_0_0_1_0_13.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 29976) (hi := 83522)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_29976 range_14_11_0_0_0_1_0_13_31776) (FixedPage.range_join range_14_11_0_0_0_1_0_13_33576 range_14_11_0_0_0_1_0_13_35376)) (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_37176 range_14_11_0_0_0_1_0_13_38976) (FixedPage.range_join range_14_11_0_0_0_1_0_13_40776 range_14_11_0_0_0_1_0_13_42576))) (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_44376 range_14_11_0_0_0_1_0_13_46176) (FixedPage.range_join range_14_11_0_0_0_1_0_13_47976 range_14_11_0_0_0_1_0_13_49776)) (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_51576 range_14_11_0_0_0_1_0_13_53376) (FixedPage.range_join range_14_11_0_0_0_1_0_13_55176 range_14_11_0_0_0_1_0_13_56976)))) (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_58776 range_14_11_0_0_0_1_0_13_60576) (FixedPage.range_join range_14_11_0_0_0_1_0_13_62376 range_14_11_0_0_0_1_0_13_64176)) (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_65976 range_14_11_0_0_0_1_0_13_67776) (FixedPage.range_join range_14_11_0_0_0_1_0_13_69576 range_14_11_0_0_0_1_0_13_71376))) (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_13_73176 range_14_11_0_0_0_1_0_13_74976) (FixedPage.range_join range_14_11_0_0_0_1_0_13_76776 range_14_11_0_0_0_1_0_13_78576)) (FixedPage.range_join range_14_11_0_0_0_1_0_13_80376 range_14_11_0_0_0_1_0_13_82176))))

theorem range_14_11_0_0_0_1_0_1681 : state_14_11_0_0_0_1_0.RangeChecked 100000 1681 1682 := by
  apply FixedPage.range_of_childAt (x := 1681) (child := ⟨5, ⟨1682, 46852832, 46851269, [2, 3, 5, 7, 13, 67, 41]⟩, [2, 29, 29, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_11_0_0_0_1_0_13

theorem range_14_11_0_0_0_1_0_1682 : state_14_11_0_0_0_1_0.RangeChecked 100000 1682 1741 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_11_0_0_0_1_0_21 : FixedPage := ⟨5, ⟨1742, 55712, 55709, [2, 3, 5, 7, 13, 67, 1741]⟩, [2, 13, 67, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_11_0_0_0_1_0_21_18570 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 18570 20370 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_20370 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 20370 22170 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_22170 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 22170 23970 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_23970 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 23970 25770 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_25770 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 25770 27570 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_27570 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 27570 29370 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_29370 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 29370 31170 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_31170 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 31170 32970 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_32970 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 32970 34770 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_34770 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 34770 36570 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_36570 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 36570 38370 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_38370 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 38370 40170 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_40170 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 40170 41970 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_41970 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 41970 43770 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_43770 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 43770 45570 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_45570 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 45570 47370 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_47370 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 47370 49170 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_21_49170 : state_14_11_0_0_0_1_0_21.RangeChecked 100000 49170 50289 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_11_0_0_0_1_0_21 : state_14_11_0_0_0_1_0_21.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 18570) (hi := 50289)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_21_18570 range_14_11_0_0_0_1_0_21_20370) (FixedPage.range_join range_14_11_0_0_0_1_0_21_22170 range_14_11_0_0_0_1_0_21_23970)) (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_21_25770 range_14_11_0_0_0_1_0_21_27570) (FixedPage.range_join range_14_11_0_0_0_1_0_21_29370 range_14_11_0_0_0_1_0_21_31170))) (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_21_32970 range_14_11_0_0_0_1_0_21_34770) (FixedPage.range_join range_14_11_0_0_0_1_0_21_36570 range_14_11_0_0_0_1_0_21_38370)) (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_21_40170 range_14_11_0_0_0_1_0_21_41970) (FixedPage.range_join range_14_11_0_0_0_1_0_21_43770 range_14_11_0_0_0_1_0_21_45570)))) (FixedPage.range_join range_14_11_0_0_0_1_0_21_47370 range_14_11_0_0_0_1_0_21_49170))

theorem range_14_11_0_0_0_1_0_1741 : state_14_11_0_0_0_1_0.RangeChecked 100000 1741 1742 := by
  apply FixedPage.range_of_childAt (x := 1741) (child := ⟨5, ⟨1742, 55712, 55709, [2, 3, 5, 7, 13, 67, 1741]⟩, [2, 13, 67, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_11_0_0_0_1_0_21

theorem range_14_11_0_0_0_1_0_1742 : state_14_11_0_0_0_1_0.RangeChecked 100000 1742 3542 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_3542 : state_14_11_0_0_0_1_0.RangeChecked 100000 3542 5342 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_11_0_0_0_1_0_5342 : state_14_11_0_0_0_1_0.RangeChecked 100000 5342 6039 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_11_0_0_0_1_0 : state_14_11_0_0_0_1_0.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 1592) (hi := 6039)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_1592 range_14_11_0_0_0_1_0_1681) (FixedPage.range_join range_14_11_0_0_0_1_0_1682 range_14_11_0_0_0_1_0_1741)) (FixedPage.range_join (FixedPage.range_join range_14_11_0_0_0_1_0_1742 range_14_11_0_0_0_1_0_3542) range_14_11_0_0_0_1_0_5342))

theorem page_14_11_0_0_0_1_1 : (⟨6, ⟨72, 29536, 29493, [2, 3, 5, 7, 13, 71]⟩, [2, 2, 2, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

def state_14_11_0_0_0_1_2 : FixedPage := ⟨6, ⟨74, 121472, 121249, [2, 3, 5, 7, 13, 73]⟩, [2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_11_0_0_0_1_2_544 : state_14_11_0_0_0_1_2.RangeChecked 100000 544 1766 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_11_0_0_0_1_2 : state_14_11_0_0_0_1_2.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 544) (hi := 1766)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact range_14_11_0_0_0_1_2_544

theorem page_14_11_0_0_0_1_3 : (⟨6, ⟨80, 16432, 16385, [2, 3, 5, 7, 13, 79]⟩, [2, 2, 2, 2, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_4 : (⟨6, ⟨84, 69056, 68817, [2, 3, 5, 7, 13, 83]⟩, [2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_5 : (⟨6, ⟨90, 148096, 147465, [2, 3, 5, 7, 13, 89]⟩, [2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_6 : (⟨6, ⟨98, 161408, 160573, [2, 3, 5, 7, 13, 97]⟩, [2, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_7 : (⟨6, ⟨102, 168064, 167127, [2, 3, 5, 7, 13, 101]⟩, [2, 3, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_8 : (⟨6, ⟨104, 3296, 3277, [2, 3, 5, 7, 13, 103]⟩, [2, 2, 2, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_9 : (⟨6, ⟨108, 89024, 88479, [2, 3, 5, 7, 13, 107]⟩, [2, 2, 3, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_10 : (⟨6, ⟨110, 181376, 180235, [2, 3, 5, 7, 13, 109]⟩, [2, 5, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_11 : (⟨6, ⟨114, 1664, 1653, [2, 3, 5, 7, 13, 113]⟩, [2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_12 : (⟨6, ⟨122, 201344, 199897, [2, 3, 5, 7, 13, 11]⟩, [2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_13 : (⟨6, ⟨128, 3302, 3277, [2, 3, 5, 7, 13, 127]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_14 : (⟨6, ⟨132, 108992, 108141, [2, 3, 5, 7, 13, 131]⟩, [2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_15 : (⟨6, ⟨138, 227968, 226113, [2, 3, 5, 7, 13, 137]⟩, [2, 3, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_16 : (⟨6, ⟨140, 115648, 114695, [2, 3, 5, 7, 13, 139]⟩, [2, 2, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_17 : (⟨6, ⟨150, 247936, 245775, [2, 3, 5, 7, 13, 149]⟩, [2, 3, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_18 : (⟨6, ⟨152, 62816, 62263, [2, 3, 5, 7, 13, 151]⟩, [2, 2, 2, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_19 : (⟨6, ⟨158, 261248, 258883, [2, 3, 5, 7, 13, 157]⟩, [2, 79, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_20 : (⟨6, ⟨164, 135616, 134357, [2, 3, 5, 7, 13, 163]⟩, [2, 2, 41, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_21 : (⟨6, ⟨168, 69472, 68817, [2, 3, 5, 7, 13, 167]⟩, [2, 2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_22 : (⟨6, ⟨174, 287872, 285099, [2, 3, 5, 7, 13, 173]⟩, [2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_23 : (⟨6, ⟨180, 148928, 147465, [2, 3, 5, 7, 13, 179]⟩, [2, 2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_24 : (⟨6, ⟨182, 23168, 22939, [2, 3, 5, 7, 13, 181]⟩, [2, 7, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_25 : (⟨6, ⟨192, 9932, 9831, [2, 3, 5, 7, 13, 191]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_26 : (⟨6, ⟨194, 321152, 317869, [2, 3, 5, 7, 13, 193]⟩, [2, 97, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_27 : (⟨6, ⟨198, 327808, 324423, [2, 3, 5, 7, 13, 197]⟩, [2, 3, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_28 : (⟨6, ⟨200, 82784, 81925, [2, 3, 5, 7, 13, 199]⟩, [2, 2, 2, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_29 : (⟨6, ⟨212, 175552, 173681, [2, 3, 5, 7, 13, 211]⟩, [2, 2, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_30 : (⟨6, ⟨224, 23192, 22939, [2, 3, 5, 7, 13, 223]⟩, [2, 2, 2, 2, 2, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_31 : (⟨6, ⟨228, 188864, 186789, [2, 3, 5, 7, 13, 227]⟩, [2, 2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_32 : (⟨6, ⟨230, 381056, 376855, [2, 3, 5, 7, 13, 229]⟩, [2, 5, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_33 : (⟨6, ⟨234, 29824, 29493, [2, 3, 5, 7, 13, 233]⟩, [2, 3, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_34 : (⟨6, ⟨240, 49712, 49155, [2, 3, 5, 7, 13, 239]⟩, [2, 2, 2, 2, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_35 : (⟨6, ⟨242, 401024, 396517, [2, 3, 5, 7, 13, 241]⟩, [2, 11, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_36 : (⟨6, ⟨252, 208832, 206451, [2, 3, 5, 7, 13, 251]⟩, [2, 2, 3, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_37 : (⟨6, ⟨258, 427648, 422733, [2, 3, 5, 7, 13, 257]⟩, [2, 3, 43, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_38 : (⟨6, ⟨264, 109408, 108141, [2, 3, 5, 7, 13, 263]⟩, [2, 2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_39 : (⟨6, ⟨270, 447616, 442395, [2, 3, 5, 7, 13, 269]⟩, [2, 3, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_40 : (⟨6, ⟨272, 56368, 55709, [2, 3, 5, 7, 13, 271]⟩, [2, 2, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_41 : (⟨6, ⟨278, 460928, 455503, [2, 3, 5, 7, 13, 277]⟩, [2, 139, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_42 : (⟨6, ⟨282, 467584, 462057, [2, 3, 5, 7, 13, 281]⟩, [2, 3, 47, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_43 : (⟨6, ⟨284, 235456, 232667, [2, 3, 5, 7, 13, 283]⟩, [2, 2, 71, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_44 : (⟨6, ⟨290, 480896, 475165, [2, 3, 5, 7, 13, 17]⟩, [2, 5, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_45 : (⟨6, ⟨294, 487552, 481719, [2, 3, 5, 7, 13, 293]⟩, [2, 3, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_46 : (⟨6, ⟨308, 255424, 252329, [2, 3, 5, 7, 13, 307]⟩, [2, 2, 7, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_47 : (⟨6, ⟨312, 9952, 9831, [2, 3, 5, 7, 13, 311]⟩, [2, 2, 2, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_48 : (⟨6, ⟨314, 520832, 514489, [2, 3, 5, 7, 13, 313]⟩, [2, 157, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_49 : (⟨6, ⟨318, 527488, 521043, [2, 3, 5, 7, 13, 317]⟩, [2, 3, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_50 : (⟨6, ⟨332, 275392, 271991, [2, 3, 5, 7, 13, 331]⟩, [2, 2, 83, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_51 : (⟨6, ⟨338, 43136, 42601, [2, 3, 5, 7, 13, 337]⟩, [2, 13, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_52 : (⟨6, ⟨348, 288704, 285099, [2, 3, 5, 7, 13, 347]⟩, [2, 2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1_53 : (⟨6, ⟨350, 580736, 573475, [2, 3, 5, 7, 13, 349]⟩, [2, 5, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_1 : (⟨7, ⟨14, 3328, 3277, [2, 3, 5, 7, 13]⟩, [2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨6, ⟨68, 55744, 55709, [2, 3, 5, 7, 13, 67]⟩, [2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨72, 29536, 29493, [2, 3, 5, 7, 13, 71]⟩, [2, 2, 2, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨74, 121472, 121249, [2, 3, 5, 7, 13, 73]⟩, [2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨80, 16432, 16385, [2, 3, 5, 7, 13, 79]⟩, [2, 2, 2, 2, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨84, 69056, 68817, [2, 3, 5, 7, 13, 83]⟩, [2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨90, 148096, 147465, [2, 3, 5, 7, 13, 89]⟩, [2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨98, 161408, 160573, [2, 3, 5, 7, 13, 97]⟩, [2, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨102, 168064, 167127, [2, 3, 5, 7, 13, 101]⟩, [2, 3, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨104, 3296, 3277, [2, 3, 5, 7, 13, 103]⟩, [2, 2, 2, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨108, 89024, 88479, [2, 3, 5, 7, 13, 107]⟩, [2, 2, 3, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨110, 181376, 180235, [2, 3, 5, 7, 13, 109]⟩, [2, 5, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨114, 1664, 1653, [2, 3, 5, 7, 13, 113]⟩, [2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨122, 201344, 199897, [2, 3, 5, 7, 13, 11]⟩, [2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨128, 3302, 3277, [2, 3, 5, 7, 13, 127]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨132, 108992, 108141, [2, 3, 5, 7, 13, 131]⟩, [2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨138, 227968, 226113, [2, 3, 5, 7, 13, 137]⟩, [2, 3, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨140, 115648, 114695, [2, 3, 5, 7, 13, 139]⟩, [2, 2, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨150, 247936, 245775, [2, 3, 5, 7, 13, 149]⟩, [2, 3, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨152, 62816, 62263, [2, 3, 5, 7, 13, 151]⟩, [2, 2, 2, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨158, 261248, 258883, [2, 3, 5, 7, 13, 157]⟩, [2, 79, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨164, 135616, 134357, [2, 3, 5, 7, 13, 163]⟩, [2, 2, 41, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨168, 69472, 68817, [2, 3, 5, 7, 13, 167]⟩, [2, 2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨174, 287872, 285099, [2, 3, 5, 7, 13, 173]⟩, [2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨180, 148928, 147465, [2, 3, 5, 7, 13, 179]⟩, [2, 2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨182, 23168, 22939, [2, 3, 5, 7, 13, 181]⟩, [2, 7, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨192, 9932, 9831, [2, 3, 5, 7, 13, 191]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨194, 321152, 317869, [2, 3, 5, 7, 13, 193]⟩, [2, 97, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨198, 327808, 324423, [2, 3, 5, 7, 13, 197]⟩, [2, 3, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨200, 82784, 81925, [2, 3, 5, 7, 13, 199]⟩, [2, 2, 2, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨212, 175552, 173681, [2, 3, 5, 7, 13, 211]⟩, [2, 2, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨224, 23192, 22939, [2, 3, 5, 7, 13, 223]⟩, [2, 2, 2, 2, 2, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨228, 188864, 186789, [2, 3, 5, 7, 13, 227]⟩, [2, 2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨230, 381056, 376855, [2, 3, 5, 7, 13, 229]⟩, [2, 5, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨234, 29824, 29493, [2, 3, 5, 7, 13, 233]⟩, [2, 3, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨240, 49712, 49155, [2, 3, 5, 7, 13, 239]⟩, [2, 2, 2, 2, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨242, 401024, 396517, [2, 3, 5, 7, 13, 241]⟩, [2, 11, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨252, 208832, 206451, [2, 3, 5, 7, 13, 251]⟩, [2, 2, 3, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨258, 427648, 422733, [2, 3, 5, 7, 13, 257]⟩, [2, 3, 43, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨264, 109408, 108141, [2, 3, 5, 7, 13, 263]⟩, [2, 2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨270, 447616, 442395, [2, 3, 5, 7, 13, 269]⟩, [2, 3, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨272, 56368, 55709, [2, 3, 5, 7, 13, 271]⟩, [2, 2, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨278, 460928, 455503, [2, 3, 5, 7, 13, 277]⟩, [2, 139, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨282, 467584, 462057, [2, 3, 5, 7, 13, 281]⟩, [2, 3, 47, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨284, 235456, 232667, [2, 3, 5, 7, 13, 283]⟩, [2, 2, 71, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨290, 480896, 475165, [2, 3, 5, 7, 13, 17]⟩, [2, 5, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨294, 487552, 481719, [2, 3, 5, 7, 13, 293]⟩, [2, 3, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨308, 255424, 252329, [2, 3, 5, 7, 13, 307]⟩, [2, 2, 7, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨312, 9952, 9831, [2, 3, 5, 7, 13, 311]⟩, [2, 2, 2, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨314, 520832, 514489, [2, 3, 5, 7, 13, 313]⟩, [2, 157, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨318, 527488, 521043, [2, 3, 5, 7, 13, 317]⟩, [2, 3, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨332, 275392, 271991, [2, 3, 5, 7, 13, 331]⟩, [2, 2, 83, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨338, 43136, 42601, [2, 3, 5, 7, 13, 337]⟩, [2, 13, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨348, 288704, 285099, [2, 3, 5, 7, 13, 347]⟩, [2, 2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨350, 580736, 573475, [2, 3, 5, 7, 13, 349]⟩, [2, 5, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_11_0_0_0_1_0
    · exact page_14_11_0_0_0_1_1
    · exact page_14_11_0_0_0_1_2
    · exact page_14_11_0_0_0_1_3
    · exact page_14_11_0_0_0_1_4
    · exact page_14_11_0_0_0_1_5
    · exact page_14_11_0_0_0_1_6
    · exact page_14_11_0_0_0_1_7
    · exact page_14_11_0_0_0_1_8
    · exact page_14_11_0_0_0_1_9
    · exact page_14_11_0_0_0_1_10
    · exact page_14_11_0_0_0_1_11
    · exact page_14_11_0_0_0_1_12
    · exact page_14_11_0_0_0_1_13
    · exact page_14_11_0_0_0_1_14
    · exact page_14_11_0_0_0_1_15
    · exact page_14_11_0_0_0_1_16
    · exact page_14_11_0_0_0_1_17
    · exact page_14_11_0_0_0_1_18
    · exact page_14_11_0_0_0_1_19
    · exact page_14_11_0_0_0_1_20
    · exact page_14_11_0_0_0_1_21
    · exact page_14_11_0_0_0_1_22
    · exact page_14_11_0_0_0_1_23
    · exact page_14_11_0_0_0_1_24
    · exact page_14_11_0_0_0_1_25
    · exact page_14_11_0_0_0_1_26
    · exact page_14_11_0_0_0_1_27
    · exact page_14_11_0_0_0_1_28
    · exact page_14_11_0_0_0_1_29
    · exact page_14_11_0_0_0_1_30
    · exact page_14_11_0_0_0_1_31
    · exact page_14_11_0_0_0_1_32
    · exact page_14_11_0_0_0_1_33
    · exact page_14_11_0_0_0_1_34
    · exact page_14_11_0_0_0_1_35
    · exact page_14_11_0_0_0_1_36
    · exact page_14_11_0_0_0_1_37
    · exact page_14_11_0_0_0_1_38
    · exact page_14_11_0_0_0_1_39
    · exact page_14_11_0_0_0_1_40
    · exact page_14_11_0_0_0_1_41
    · exact page_14_11_0_0_0_1_42
    · exact page_14_11_0_0_0_1_43
    · exact page_14_11_0_0_0_1_44
    · exact page_14_11_0_0_0_1_45
    · exact page_14_11_0_0_0_1_46
    · exact page_14_11_0_0_0_1_47
    · exact page_14_11_0_0_0_1_48
    · exact page_14_11_0_0_0_1_49
    · exact page_14_11_0_0_0_1_50
    · exact page_14_11_0_0_0_1_51
    · exact page_14_11_0_0_0_1_52
    · exact page_14_11_0_0_0_1_53

theorem page_14_11_0_0_0_2 : (⟨7, ⟨18, 30464, 29493, [2, 3, 5, 7, 17]⟩, [2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_3 : (⟨7, ⟨20, 17024, 16385, [2, 3, 5, 7, 19]⟩, [2, 2, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_4 : (⟨7, ⟨24, 10304, 9831, [2, 3, 5, 7, 23]⟩, [2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_5 : (⟨7, ⟨30, 1792, 1695, [2, 3, 5, 7, 29]⟩, [2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_6 : (⟨7, ⟨32, 3472, 3277, [2, 3, 5, 7, 31]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_7 : (⟨7, ⟨38, 66304, 62263, [2, 3, 5, 7, 37]⟩, [2, 19, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_8 : (⟨7, ⟨42, 10496, 9831, [2, 3, 5, 7, 41]⟩, [2, 3, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_9 : (⟨7, ⟨44, 38528, 36047, [2, 3, 5, 7, 43]⟩, [2, 2, 11, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_10 : (⟨7, ⟨48, 10528, 9831, [2, 3, 5, 7, 47]⟩, [2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_11 : (⟨7, ⟨54, 94976, 88479, [2, 3, 5, 7, 53]⟩, [2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_12 : (⟨7, ⟨60, 52864, 49155, [2, 3, 5, 7, 59]⟩, [2, 2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_13 : (⟨7, ⟨62, 109312, 101587, [2, 3, 5, 7, 61]⟩, [2, 31, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_14 : (⟨7, ⟨68, 60032, 55709, [2, 3, 5, 7, 67]⟩, [2, 2, 17, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_15 : (⟨7, ⟨72, 31808, 29493, [2, 3, 5, 7, 71]⟩, [2, 2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0_16 : (⟨7, ⟨74, 130816, 121249, [2, 3, 5, 7, 73]⟩, [2, 37, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_0 : (⟨8, ⟨8, 3584, 3277, [2, 3, 5, 7]⟩, [2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨7, ⟨12, 9856, 9831, [2, 3, 5, 7, 11]⟩, [2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨14, 3328, 3277, [2, 3, 5, 7, 13]⟩, [2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨18, 30464, 29493, [2, 3, 5, 7, 17]⟩, [2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨20, 17024, 16385, [2, 3, 5, 7, 19]⟩, [2, 2, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨24, 10304, 9831, [2, 3, 5, 7, 23]⟩, [2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨30, 1792, 1695, [2, 3, 5, 7, 29]⟩, [2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨32, 3472, 3277, [2, 3, 5, 7, 31]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨38, 66304, 62263, [2, 3, 5, 7, 37]⟩, [2, 19, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨42, 10496, 9831, [2, 3, 5, 7, 41]⟩, [2, 3, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨44, 38528, 36047, [2, 3, 5, 7, 43]⟩, [2, 2, 11, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨48, 10528, 9831, [2, 3, 5, 7, 47]⟩, [2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨54, 94976, 88479, [2, 3, 5, 7, 53]⟩, [2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨60, 52864, 49155, [2, 3, 5, 7, 59]⟩, [2, 2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨62, 109312, 101587, [2, 3, 5, 7, 61]⟩, [2, 31, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨68, 60032, 55709, [2, 3, 5, 7, 67]⟩, [2, 2, 17, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨72, 31808, 29493, [2, 3, 5, 7, 71]⟩, [2, 2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨74, 130816, 121249, [2, 3, 5, 7, 73]⟩, [2, 37, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_11_0_0_0_0
    · exact page_14_11_0_0_0_1
    · exact page_14_11_0_0_0_2
    · exact page_14_11_0_0_0_3
    · exact page_14_11_0_0_0_4
    · exact page_14_11_0_0_0_5
    · exact page_14_11_0_0_0_6
    · exact page_14_11_0_0_0_7
    · exact page_14_11_0_0_0_8
    · exact page_14_11_0_0_0_9
    · exact page_14_11_0_0_0_10
    · exact page_14_11_0_0_0_11
    · exact page_14_11_0_0_0_12
    · exact page_14_11_0_0_0_13
    · exact page_14_11_0_0_0_14
    · exact page_14_11_0_0_0_15
    · exact page_14_11_0_0_0_16

theorem page_14_11_0_0_1 : (⟨8, ⟨12, 11264, 9831, [2, 3, 5, 11]⟩, [2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_2 : (⟨8, ⟨14, 26624, 22939, [2, 3, 5, 13]⟩, [2, 7, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_3 : (⟨8, ⟨18, 34816, 29493, [2, 3, 5, 17]⟩, [2, 3, 3, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_4 : (⟨8, ⟨20, 19456, 16385, [2, 3, 5, 19]⟩, [2, 2, 5, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_5 : (⟨8, ⟨24, 11776, 9831, [2, 3, 5, 23]⟩, [2, 2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_6 : (⟨8, ⟨30, 2048, 1695, [2, 3, 5, 29]⟩, [2, 3, 5, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0_7 : (⟨8, ⟨32, 3968, 3277, [2, 3, 5, 31]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_0 : (⟨9, ⟨6, 4096, 3277, [2, 3, 5]⟩, [2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨8, ⟨8, 3584, 3277, [2, 3, 5, 7]⟩, [2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨12, 11264, 9831, [2, 3, 5, 11]⟩, [2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨14, 26624, 22939, [2, 3, 5, 13]⟩, [2, 7, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨18, 34816, 29493, [2, 3, 5, 17]⟩, [2, 3, 3, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨20, 19456, 16385, [2, 3, 5, 19]⟩, [2, 2, 5, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨24, 11776, 9831, [2, 3, 5, 23]⟩, [2, 2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨30, 2048, 1695, [2, 3, 5, 29]⟩, [2, 3, 5, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨32, 3968, 3277, [2, 3, 5, 31]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_11_0_0_0
    · exact page_14_11_0_0_1
    · exact page_14_11_0_0_2
    · exact page_14_11_0_0_3
    · exact page_14_11_0_0_4
    · exact page_14_11_0_0_5
    · exact page_14_11_0_0_6
    · exact page_14_11_0_0_7

theorem page_14_11_0_1 : (⟨9, ⟨8, 21504, 16385, [2, 3, 7]⟩, [2, 2, 2, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_2 : (⟨9, ⟨12, 22528, 16385, [2, 3, 11]⟩, [2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_3 : (⟨9, ⟨14, 159744, 114695, [2, 3, 13]⟩, [2, 7, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_4 : (⟨9, ⟨18, 69632, 49155, [2, 3, 17]⟩, [2, 3, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0_5 : (⟨9, ⟨20, 116736, 81925, [2, 3, 19]⟩, [2, 2, 5, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_0 : (⟨10, ⟨4, 24576, 16385, [2, 3]⟩, [2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨9, ⟨6, 4096, 3277, [2, 3, 5]⟩, [2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨8, 21504, 16385, [2, 3, 7]⟩, [2, 2, 2, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨12, 22528, 16385, [2, 3, 11]⟩, [2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨14, 159744, 114695, [2, 3, 13]⟩, [2, 7, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨18, 69632, 49155, [2, 3, 17]⟩, [2, 3, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨20, 116736, 81925, [2, 3, 19]⟩, [2, 2, 5, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_11_0_0
    · exact page_14_11_0_1
    · exact page_14_11_0_2
    · exact page_14_11_0_3
    · exact page_14_11_0_4
    · exact page_14_11_0_5

theorem page_14_11_1 : (⟨10, ⟨6, 16384, 9831, [2, 5]⟩, [2, 3, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_2 : (⟨10, ⟨8, 28672, 16385, [2, 7]⟩, [2, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_3 : (⟨10, ⟨10, 147456, 81925, [2, 3]⟩, [2, 5, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11_4 : (⟨10, ⟨12, 90112, 49155, [2, 11]⟩, [2, 2, 3, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_11 : (⟨11, ⟨2, 32768, 16385, [2]⟩, [5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨10, ⟨4, 24576, 16385, [2, 3]⟩, [2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨6, 16384, 9831, [2, 5]⟩, [2, 3, 5, 29, 113]⟩,
    ⟨10, ⟨8, 28672, 16385, [2, 7]⟩, [2, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨10, 147456, 81925, [2, 3]⟩, [2, 5, 5, 29, 113]⟩,
    ⟨10, ⟨12, 90112, 49155, [2, 11]⟩, [2, 2, 3, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact page_14_11_0
    · exact page_14_11_1
    · exact page_14_11_2
    · exact page_14_11_3
    · exact page_14_11_4

end OMA.ComponentSearch

/- Enumerated fixed-exponent pages with independently checked child lists.
CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

theorem page_14_12_0_0_0_0 : (⟨8, ⟨12, 9856, 9831, [2, 3, 5, 7, 11]⟩, [2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_0 : (⟨7, ⟨68, 55744, 55709, [2, 3, 5, 7, 13, 67]⟩, [2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_1 : (⟨7, ⟨72, 29536, 29493, [2, 3, 5, 7, 13, 71]⟩, [2, 2, 2, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

def state_14_12_0_0_0_1_2 : FixedPage := ⟨7, ⟨74, 121472, 121249, [2, 3, 5, 7, 13, 73]⟩, [2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_544 : state_14_12_0_0_0_1_2.RangeChecked 100000 544 577 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_5 : FixedPage := ⟨6, ⟨578, 35044672, 35040961, [2, 3, 5, 7, 13, 73, 577]⟩, [2, 17, 17, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_5_9443 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 9443 11243 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_11243 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 11243 13043 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_13043 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 13043 14843 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_14843 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 14843 16643 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_16643 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 16643 18443 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_18443 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 18443 20243 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_20243 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 20243 22043 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_22043 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 22043 23843 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_23843 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 23843 25643 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_25643 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 25643 27443 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_5_27443 : state_14_12_0_0_0_1_2_5.RangeChecked 100000 27443 27748 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_5 : state_14_12_0_0_0_1_2_5.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 9443) (hi := 27748)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_5_9443 range_14_12_0_0_0_1_2_5_11243) (FixedPage.range_join range_14_12_0_0_0_1_2_5_13043 range_14_12_0_0_0_1_2_5_14843)) (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_5_16643 range_14_12_0_0_0_1_2_5_18443) (FixedPage.range_join range_14_12_0_0_0_1_2_5_20243 range_14_12_0_0_0_1_2_5_22043))) (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_5_23843 range_14_12_0_0_0_1_2_5_25643) range_14_12_0_0_0_1_2_5_27443))

theorem range_14_12_0_0_0_1_2_577 : state_14_12_0_0_0_1_2.RangeChecked 100000 577 578 := by
  apply FixedPage.range_of_childAt (x := 577) (child := ⟨6, ⟨578, 35044672, 35040961, [2, 3, 5, 7, 13, 73, 577]⟩, [2, 17, 17, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_5

theorem range_14_12_0_0_0_1_2_578 : state_14_12_0_0_0_1_2.RangeChecked 100000 578 613 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_11 : FixedPage := ⟨6, ⟨614, 37231168, 37223443, [2, 3, 5, 7, 13, 73, 613]⟩, [2, 307, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_11_4819 : state_14_12_0_0_0_1_2_11.RangeChecked 100000 4819 6619 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_11_6619 : state_14_12_0_0_0_1_2_11.RangeChecked 100000 6619 8419 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_11_8419 : state_14_12_0_0_0_1_2_11.RangeChecked 100000 8419 10219 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_11_10219 : state_14_12_0_0_0_1_2_11.RangeChecked 100000 10219 12019 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_11_12019 : state_14_12_0_0_0_1_2_11.RangeChecked 100000 12019 13819 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_11_13819 : state_14_12_0_0_0_1_2_11.RangeChecked 100000 13819 14764 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_11 : state_14_12_0_0_0_1_2_11.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 4819) (hi := 14764)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_11_4819 range_14_12_0_0_0_1_2_11_6619) (FixedPage.range_join range_14_12_0_0_0_1_2_11_8419 range_14_12_0_0_0_1_2_11_10219)) (FixedPage.range_join range_14_12_0_0_0_1_2_11_12019 range_14_12_0_0_0_1_2_11_13819))

theorem range_14_12_0_0_0_1_2_613 : state_14_12_0_0_0_1_2.RangeChecked 100000 613 614 := by
  apply FixedPage.range_of_childAt (x := 613) (child := ⟨6, ⟨614, 37231168, 37223443, [2, 3, 5, 7, 13, 73, 613]⟩, [2, 307, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_11

theorem range_14_12_0_0_0_1_2_614 : state_14_12_0_0_0_1_2.RangeChecked 100000 614 661 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_20 : FixedPage := ⟨6, ⟨662, 40146496, 40133419, [2, 3, 5, 7, 13, 73, 661]⟩, [2, 331, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_20_3070 : state_14_12_0_0_0_1_2_20.RangeChecked 100000 3070 4870 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_20_4870 : state_14_12_0_0_0_1_2_20.RangeChecked 100000 4870 6670 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_20_6670 : state_14_12_0_0_0_1_2_20.RangeChecked 100000 6670 8470 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_20_8470 : state_14_12_0_0_0_1_2_20.RangeChecked 100000 8470 10270 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_20_10270 : state_14_12_0_0_0_1_2_20.RangeChecked 100000 10270 11261 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_20 : state_14_12_0_0_0_1_2_20.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 3070) (hi := 11261)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_20_3070 range_14_12_0_0_0_1_2_20_4870) (FixedPage.range_join range_14_12_0_0_0_1_2_20_6670 range_14_12_0_0_0_1_2_20_8470)) range_14_12_0_0_0_1_2_20_10270)

theorem range_14_12_0_0_0_1_2_661 : state_14_12_0_0_0_1_2.RangeChecked 100000 661 662 := by
  apply FixedPage.range_of_childAt (x := 661) (child := ⟨6, ⟨662, 40146496, 40133419, [2, 3, 5, 7, 13, 73, 661]⟩, [2, 331, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_20

theorem range_14_12_0_0_0_1_2_662 : state_14_12_0_0_0_1_2.RangeChecked 100000 662 673 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_21 : FixedPage := ⟨6, ⟨674, 40875328, 40860913, [2, 3, 5, 7, 13, 73, 673]⟩, [2, 337, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_21_2835 : state_14_12_0_0_0_1_2_21.RangeChecked 100000 2835 4635 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_21_4635 : state_14_12_0_0_0_1_2_21.RangeChecked 100000 4635 6435 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_21_6435 : state_14_12_0_0_0_1_2_21.RangeChecked 100000 6435 8235 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_21_8235 : state_14_12_0_0_0_1_2_21.RangeChecked 100000 8235 9763 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_21 : state_14_12_0_0_0_1_2_21.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 2835) (hi := 9763)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_21_2835 range_14_12_0_0_0_1_2_21_4635) (FixedPage.range_join range_14_12_0_0_0_1_2_21_6435 range_14_12_0_0_0_1_2_21_8235))

theorem range_14_12_0_0_0_1_2_673 : state_14_12_0_0_0_1_2.RangeChecked 100000 673 674 := by
  apply FixedPage.range_of_childAt (x := 673) (child := ⟨6, ⟨674, 40875328, 40860913, [2, 3, 5, 7, 13, 73, 673]⟩, [2, 337, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_21

theorem range_14_12_0_0_0_1_2_674 : state_14_12_0_0_0_1_2.RangeChecked 100000 674 841 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_46 : FixedPage := ⟨6, ⟨842, 1761344, 1760201, [2, 3, 5, 7, 13, 73, 29]⟩, [2, 421, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_46_1540 : state_14_12_0_0_0_1_2_46.RangeChecked 100000 1540 3340 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_46_3340 : state_14_12_0_0_0_1_2_46.RangeChecked 100000 3340 5140 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_46_5140 : state_14_12_0_0_0_1_2_46.RangeChecked 100000 5140 5500 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_46 : state_14_12_0_0_0_1_2_46.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 1540) (hi := 5500)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_46_1540 range_14_12_0_0_0_1_2_46_3340) range_14_12_0_0_0_1_2_46_5140)

theorem range_14_12_0_0_0_1_2_841 : state_14_12_0_0_0_1_2.RangeChecked 100000 841 842 := by
  apply FixedPage.range_of_childAt (x := 841) (child := ⟨6, ⟨842, 1761344, 1760201, [2, 3, 5, 7, 13, 73, 29]⟩, [2, 421, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_46

theorem range_14_12_0_0_0_1_2_842 : state_14_12_0_0_0_1_2.RangeChecked 100000 842 961 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_63 : FixedPage := ⟨6, ⟨962, 4489792, 4486213, [2, 3, 5, 7, 13, 73, 31]⟩, [2, 13, 37, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_63_1254 : state_14_12_0_0_0_1_2_63.RangeChecked 100000 1254 1681 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_63_61 : FixedPage := ⟨5, ⟨1682, 3773670176, 3772905133, [2, 3, 5, 7, 13, 73, 31, 41]⟩, [2, 29, 29, 2, 13, 37, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_63_61_4932 : state_14_12_0_0_0_1_2_63_61.RangeChecked 100000 4932 6732 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_61_6732 : state_14_12_0_0_0_1_2_63_61.RangeChecked 100000 6732 8532 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_61_8532 : state_14_12_0_0_0_1_2_63_61.RangeChecked 100000 8532 10332 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_61_10332 : state_14_12_0_0_0_1_2_63_61.RangeChecked 100000 10332 12132 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_61_12132 : state_14_12_0_0_0_1_2_63_61.RangeChecked 100000 12132 13932 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_61_13932 : state_14_12_0_0_0_1_2_63_61.RangeChecked 100000 13932 14153 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_63_61 : state_14_12_0_0_0_1_2_63_61.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 4932) (hi := 14153)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_63_61_4932 range_14_12_0_0_0_1_2_63_61_6732) (FixedPage.range_join range_14_12_0_0_0_1_2_63_61_8532 range_14_12_0_0_0_1_2_63_61_10332)) (FixedPage.range_join range_14_12_0_0_0_1_2_63_61_12132 range_14_12_0_0_0_1_2_63_61_13932))

theorem range_14_12_0_0_0_1_2_63_1681 : state_14_12_0_0_0_1_2_63.RangeChecked 100000 1681 1682 := by
  apply FixedPage.range_of_childAt (x := 1681) (child := ⟨5, ⟨1682, 3773670176, 3772905133, [2, 3, 5, 7, 13, 73, 31, 41]⟩, [2, 29, 29, 2, 13, 37, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_63_61

theorem range_14_12_0_0_0_1_2_63_1682 : state_14_12_0_0_0_1_2_63.RangeChecked 100000 1682 2293 := by
  apply FixedPage.range_checked
  decide +kernel

def state_14_12_0_0_0_1_2_63_141 : FixedPage := ⟨5, ⟨2294, 166049888, 165989881, [2, 3, 5, 7, 13, 73, 31, 2293]⟩, [2, 31, 37, 2, 13, 37, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩

theorem range_14_12_0_0_0_1_2_63_141_2767 : state_14_12_0_0_0_1_2_63_141.RangeChecked 100000 2767 4567 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_141_4567 : state_14_12_0_0_0_1_2_63_141.RangeChecked 100000 4567 6367 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_141_6367 : state_14_12_0_0_0_1_2_63_141.RangeChecked 100000 6367 8167 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_141_8167 : state_14_12_0_0_0_1_2_63_141.RangeChecked 100000 8167 8993 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_63_141 : state_14_12_0_0_0_1_2_63_141.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 2767) (hi := 8993)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_63_141_2767 range_14_12_0_0_0_1_2_63_141_4567) (FixedPage.range_join range_14_12_0_0_0_1_2_63_141_6367 range_14_12_0_0_0_1_2_63_141_8167))

theorem range_14_12_0_0_0_1_2_63_2293 : state_14_12_0_0_0_1_2_63.RangeChecked 100000 2293 2294 := by
  apply FixedPage.range_of_childAt (x := 2293) (child := ⟨5, ⟨2294, 166049888, 165989881, [2, 3, 5, 7, 13, 73, 31, 2293]⟩, [2, 31, 37, 2, 13, 37, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_63_141

theorem range_14_12_0_0_0_1_2_63_2294 : state_14_12_0_0_0_1_2_63.RangeChecked 100000 2294 4094 := by
  apply FixedPage.range_checked
  decide +kernel

theorem range_14_12_0_0_0_1_2_63_4094 : state_14_12_0_0_0_1_2_63.RangeChecked 100000 4094 4556 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2_63 : state_14_12_0_0_0_1_2_63.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 1254) (hi := 4556)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_63_1254 range_14_12_0_0_0_1_2_63_1681) (FixedPage.range_join range_14_12_0_0_0_1_2_63_1682 range_14_12_0_0_0_1_2_63_2293)) (FixedPage.range_join range_14_12_0_0_0_1_2_63_2294 range_14_12_0_0_0_1_2_63_4094))

theorem range_14_12_0_0_0_1_2_961 : state_14_12_0_0_0_1_2.RangeChecked 100000 961 962 := by
  apply FixedPage.range_of_childAt (x := 961) (child := ⟨6, ⟨962, 4489792, 4486213, [2, 3, 5, 7, 13, 73, 31]⟩, [2, 13, 37, 2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩)
  · decide +kernel
  · exact page_14_12_0_0_0_1_2_63

theorem range_14_12_0_0_0_1_2_962 : state_14_12_0_0_0_1_2.RangeChecked 100000 962 2355 := by
  apply FixedPage.range_checked
  decide +kernel

theorem page_14_12_0_0_0_1_2 : state_14_12_0_0_0_1_2.check 100000 = true := by
  apply FixedPage.check_of_range (lo := 544) (hi := 2355)
  · decide
  · apply FixedPage.options_of_rangeInfo
    decide +kernel
  · exact (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_544 range_14_12_0_0_0_1_2_577) (FixedPage.range_join range_14_12_0_0_0_1_2_578 range_14_12_0_0_0_1_2_613)) (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_614 range_14_12_0_0_0_1_2_661) (FixedPage.range_join range_14_12_0_0_0_1_2_662 range_14_12_0_0_0_1_2_673))) (FixedPage.range_join (FixedPage.range_join (FixedPage.range_join range_14_12_0_0_0_1_2_674 range_14_12_0_0_0_1_2_841) (FixedPage.range_join range_14_12_0_0_0_1_2_842 range_14_12_0_0_0_1_2_961)) range_14_12_0_0_0_1_2_962))

theorem page_14_12_0_0_0_1_3 : (⟨7, ⟨80, 16432, 16385, [2, 3, 5, 7, 13, 79]⟩, [2, 2, 2, 2, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_4 : (⟨7, ⟨84, 69056, 68817, [2, 3, 5, 7, 13, 83]⟩, [2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_5 : (⟨7, ⟨90, 148096, 147465, [2, 3, 5, 7, 13, 89]⟩, [2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_6 : (⟨7, ⟨98, 161408, 160573, [2, 3, 5, 7, 13, 97]⟩, [2, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_7 : (⟨7, ⟨102, 168064, 167127, [2, 3, 5, 7, 13, 101]⟩, [2, 3, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_8 : (⟨7, ⟨104, 3296, 3277, [2, 3, 5, 7, 13, 103]⟩, [2, 2, 2, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_9 : (⟨7, ⟨108, 89024, 88479, [2, 3, 5, 7, 13, 107]⟩, [2, 2, 3, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_10 : (⟨7, ⟨110, 181376, 180235, [2, 3, 5, 7, 13, 109]⟩, [2, 5, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_11 : (⟨7, ⟨114, 1664, 1653, [2, 3, 5, 7, 13, 113]⟩, [2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_0 : (⟨6, ⟨140, 6996704, 6996395, [2, 3, 5, 7, 13, 11, 139]⟩, [2, 2, 5, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_1 : (⟨6, ⟨150, 15000128, 14992275, [2, 3, 5, 7, 13, 11, 149]⟩, [2, 3, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_2 : (⟨6, ⟨152, 3800368, 3798043, [2, 3, 5, 7, 13, 11, 151]⟩, [2, 2, 2, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_3 : (⟨6, ⟨158, 15805504, 15791863, [2, 3, 5, 7, 13, 11, 157]⟩, [2, 79, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_4 : (⟨6, ⟨164, 8204768, 8195777, [2, 3, 5, 7, 13, 11, 163]⟩, [2, 2, 41, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_5 : (⟨6, ⟨168, 4203056, 4197837, [2, 3, 5, 7, 13, 11, 167]⟩, [2, 2, 2, 3, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_6 : (⟨6, ⟨174, 17416256, 17391039, [2, 3, 5, 7, 13, 11, 173]⟩, [2, 3, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_7 : (⟨6, ⟨180, 9010144, 8995365, [2, 3, 5, 7, 13, 11, 179]⟩, [2, 2, 3, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_8 : (⟨6, ⟨182, 1401664, 1399279, [2, 3, 5, 7, 13, 11, 181]⟩, [2, 7, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_9 : (⟨6, ⟨192, 600886, 599691, [2, 3, 5, 7, 13, 11, 191]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_10 : (⟨6, ⟨194, 19429696, 19390009, [2, 3, 5, 7, 13, 11, 193]⟩, [2, 97, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_11 : (⟨6, ⟨198, 1802944, 1799073, [2, 3, 5, 7, 13, 11, 197]⟩, [2, 3, 3, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_12 : (⟨6, ⟨200, 5008432, 4997425, [2, 3, 5, 7, 13, 11, 199]⟩, [2, 2, 2, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_13 : (⟨6, ⟨212, 10620896, 10594541, [2, 3, 5, 7, 13, 11, 211]⟩, [2, 2, 53, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_14 : (⟨6, ⟨224, 1403116, 1399279, [2, 3, 5, 7, 13, 11, 223]⟩, [2, 2, 2, 2, 2, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_15 : (⟨6, ⟨228, 11426272, 11394129, [2, 3, 5, 7, 13, 11, 227]⟩, [2, 2, 3, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_16 : (⟨6, ⟨230, 23053888, 22988155, [2, 3, 5, 7, 13, 11, 229]⟩, [2, 5, 23, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_17 : (⟨6, ⟨234, 1804352, 1799073, [2, 3, 5, 7, 13, 11, 233]⟩, [2, 3, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_18 : (⟨6, ⟨240, 3007576, 2998455, [2, 3, 5, 7, 13, 11, 239]⟩, [2, 2, 2, 2, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_19 : (⟨6, ⟨242, 200512, 199897, [2, 3, 5, 7, 13, 11, 241]⟩, [2, 11, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_20 : (⟨6, ⟨252, 12634336, 12593511, [2, 3, 5, 7, 13, 11, 251]⟩, [2, 2, 3, 3, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_21 : (⟨6, ⟨258, 25872704, 25786713, [2, 3, 5, 7, 13, 11, 257]⟩, [2, 3, 43, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_22 : (⟨6, ⟨264, 601744, 599691, [2, 3, 5, 7, 13, 11, 263]⟩, [2, 2, 2, 3, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_23 : (⟨6, ⟨270, 27080768, 26986095, [2, 3, 5, 7, 13, 11, 269]⟩, [2, 3, 3, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_24 : (⟨6, ⟨272, 3410264, 3398249, [2, 3, 5, 7, 13, 11, 271]⟩, [2, 2, 2, 2, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_25 : (⟨6, ⟨278, 27886144, 27785683, [2, 3, 5, 7, 13, 11, 277]⟩, [2, 139, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_26 : (⟨6, ⟨282, 28288832, 28185477, [2, 3, 5, 7, 13, 11, 281]⟩, [2, 3, 47, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_27 : (⟨6, ⟨284, 14245088, 14192687, [2, 3, 5, 7, 13, 11, 283]⟩, [2, 2, 71, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_28 : (⟨6, ⟨290, 29094208, 28985065, [2, 3, 5, 7, 13, 11, 17]⟩, [2, 5, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_29 : (⟨6, ⟨294, 29496896, 29384859, [2, 3, 5, 7, 13, 11, 293]⟩, [2, 3, 7, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_30 : (⟨6, ⟨308, 1404832, 1399279, [2, 3, 5, 7, 13, 11, 307]⟩, [2, 2, 7, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_31 : (⟨6, ⟨312, 602096, 599691, [2, 3, 5, 7, 13, 11, 311]⟩, [2, 2, 2, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_32 : (⟨6, ⟨314, 31510336, 31383829, [2, 3, 5, 7, 13, 11, 313]⟩, [2, 157, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_33 : (⟨6, ⟨318, 31913024, 31783623, [2, 3, 5, 7, 13, 11, 317]⟩, [2, 3, 53, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_34 : (⟨6, ⟨332, 16661216, 16591451, [2, 3, 5, 7, 13, 11, 331]⟩, [2, 2, 83, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_35 : (⟨6, ⟨338, 2609728, 2598661, [2, 3, 5, 7, 13, 11, 337]⟩, [2, 13, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_36 : (⟨6, ⟨348, 17466592, 17391039, [2, 3, 5, 7, 13, 11, 347]⟩, [2, 2, 3, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_37 : (⟨6, ⟨350, 35134528, 34981975, [2, 3, 5, 7, 13, 11, 349]⟩, [2, 5, 5, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_38 : (⟨6, ⟨354, 35537216, 35381769, [2, 3, 5, 7, 13, 11, 353]⟩, [2, 3, 59, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_39 : (⟨6, ⟨360, 9035312, 8995365, [2, 3, 5, 7, 13, 11, 359]⟩, [2, 2, 2, 3, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_40 : (⟨6, ⟨362, 36342592, 36181357, [2, 3, 5, 7, 13, 11, 19]⟩, [2, 181, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_41 : (⟨6, ⟨368, 4618328, 4597631, [2, 3, 5, 7, 13, 11, 367]⟩, [2, 2, 2, 2, 23, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_42 : (⟨6, ⟨374, 3413696, 3398249, [2, 3, 5, 7, 13, 11, 373]⟩, [2, 11, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_43 : (⟨6, ⟨380, 19077344, 18990215, [2, 3, 5, 7, 13, 11, 379]⟩, [2, 2, 5, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_44 : (⟨6, ⟨384, 602459, 599691, [2, 3, 5, 7, 13, 11, 383]⟩, [2, 2, 2, 2, 2, 2, 2, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_45 : (⟨6, ⟨390, 3012416, 2998455, [2, 3, 5, 7, 13, 11, 389]⟩, [2, 3, 5, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_46 : (⟨6, ⟨398, 39966784, 39779503, [2, 3, 5, 7, 13, 11, 397]⟩, [2, 199, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_47 : (⟨6, ⟨402, 40369472, 40179297, [2, 3, 5, 7, 13, 11, 401]⟩, [2, 3, 67, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_48 : (⟨6, ⟨410, 41174848, 40978885, [2, 3, 5, 7, 13, 11, 409]⟩, [2, 5, 41, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_49 : (⟨6, ⟨420, 21090784, 20989185, [2, 3, 5, 7, 13, 11, 419]⟩, [2, 2, 3, 5, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_50 : (⟨6, ⟨422, 42382912, 42178267, [2, 3, 5, 7, 13, 11, 421]⟩, [2, 211, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_51 : (⟨6, ⟨432, 5423704, 5397219, [2, 3, 5, 7, 13, 11, 431]⟩, [2, 2, 2, 2, 3, 3, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_52 : (⟨6, ⟨434, 43590976, 43377649, [2, 3, 5, 7, 13, 11, 433]⟩, [2, 7, 31, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_53 : (⟨6, ⟨440, 1004432, 999485, [2, 3, 5, 7, 13, 11, 439]⟩, [2, 2, 2, 5, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_54 : (⟨6, ⟨444, 22298848, 22188567, [2, 3, 5, 7, 13, 11, 443]⟩, [2, 2, 3, 37, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_55 : (⟨6, ⟨450, 45201728, 44976825, [2, 3, 5, 7, 13, 11, 449]⟩, [2, 3, 3, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_56 : (⟨6, ⟨458, 46007104, 45776413, [2, 3, 5, 7, 13, 11, 457]⟩, [2, 229, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_57 : (⟨6, ⟨462, 4219072, 4197837, [2, 3, 5, 7, 13, 11, 461]⟩, [2, 3, 7, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_58 : (⟨6, ⟨464, 5826392, 5797013, [2, 3, 5, 7, 13, 11, 463]⟩, [2, 2, 2, 2, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_59 : (⟨6, ⟨468, 1808224, 1799073, [2, 3, 5, 7, 13, 11, 467]⟩, [2, 2, 3, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_60 : (⟨6, ⟨480, 3013868, 2998455, [2, 3, 5, 7, 13, 11, 479]⟩, [2, 2, 2, 2, 2, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_61 : (⟨6, ⟨488, 12256816, 12193717, [2, 3, 5, 7, 13, 11, 487]⟩, [2, 2, 2, 61, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_62 : (⟨6, ⟨492, 24714976, 24587331, [2, 3, 5, 7, 13, 11, 491]⟩, [2, 2, 3, 41, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_63 : (⟨6, ⟨500, 25117664, 24987125, [2, 3, 5, 7, 13, 11, 499]⟩, [2, 2, 5, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_64 : (⟨6, ⟨504, 12659504, 12593511, [2, 3, 5, 7, 13, 11, 503]⟩, [2, 2, 2, 3, 3, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_65 : (⟨6, ⟨510, 51242048, 50973735, [2, 3, 5, 7, 13, 11, 509]⟩, [2, 3, 5, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_66 : (⟨6, ⟨522, 52450112, 52173117, [2, 3, 5, 7, 13, 11, 521]⟩, [2, 3, 3, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_67 : (⟨6, ⟨524, 26325728, 26186507, [2, 3, 5, 7, 13, 11, 523]⟩, [2, 2, 131, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_68 : (⟨6, ⟨530, 53255488, 52972705, [2, 3, 5, 7, 13, 11, 23]⟩, [2, 5, 53, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_69 : (⟨6, ⟨542, 54463552, 54172087, [2, 3, 5, 7, 13, 11, 541]⟩, [2, 271, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_70 : (⟨6, ⟨548, 27533792, 27385889, [2, 3, 5, 7, 13, 11, 547]⟩, [2, 2, 137, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_71 : (⟨6, ⟨558, 56074304, 55771263, [2, 3, 5, 7, 13, 11, 557]⟩, [2, 3, 3, 31, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_72 : (⟨6, ⟨564, 28339168, 28185477, [2, 3, 5, 7, 13, 11, 563]⟩, [2, 2, 3, 47, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_73 : (⟨6, ⟨570, 57282368, 56970645, [2, 3, 5, 7, 13, 11, 569]⟩, [2, 3, 5, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_74 : (⟨6, ⟨572, 200992, 199897, [2, 3, 5, 7, 13, 11, 571]⟩, [2, 2, 11, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_75 : (⟨6, ⟨578, 58087744, 57770233, [2, 3, 5, 7, 13, 11, 577]⟩, [2, 17, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_76 : (⟨6, ⟨588, 29547232, 29384859, [2, 3, 5, 7, 13, 11, 587]⟩, [2, 2, 3, 7, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_77 : (⟨6, ⟨594, 5427136, 5397219, [2, 3, 5, 7, 13, 11, 593]⟩, [2, 3, 3, 3, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_78 : (⟨6, ⟨600, 15075632, 14992275, [2, 3, 5, 7, 13, 11, 599]⟩, [2, 2, 2, 3, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_79 : (⟨6, ⟨602, 60503872, 60168997, [2, 3, 5, 7, 13, 11, 601]⟩, [2, 7, 43, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_80 : (⟨6, ⟨608, 3819244, 3798043, [2, 3, 5, 7, 13, 11, 607]⟩, [2, 2, 2, 2, 2, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_81 : (⟨6, ⟨614, 61711936, 61368379, [2, 3, 5, 7, 13, 11, 613]⟩, [2, 307, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_82 : (⟨6, ⟨618, 62114624, 61768173, [2, 3, 5, 7, 13, 11, 617]⟩, [2, 3, 103, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_83 : (⟨6, ⟨620, 31157984, 30984035, [2, 3, 5, 7, 13, 11, 619]⟩, [2, 2, 5, 31, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_84 : (⟨6, ⟨632, 15881008, 15791863, [2, 3, 5, 7, 13, 11, 631]⟩, [2, 2, 2, 79, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_85 : (⟨6, ⟨642, 64530752, 64166937, [2, 3, 5, 7, 13, 11, 641]⟩, [2, 3, 107, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_86 : (⟨6, ⟨644, 32366048, 32183417, [2, 3, 5, 7, 13, 11, 643]⟩, [2, 2, 7, 23, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_87 : (⟨6, ⟨648, 16283696, 16191657, [2, 3, 5, 7, 13, 11, 647]⟩, [2, 2, 2, 3, 3, 3, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_88 : (⟨6, ⟨654, 65738816, 65366319, [2, 3, 5, 7, 13, 11, 653]⟩, [2, 3, 109, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_89 : (⟨6, ⟨660, 3015584, 2998455, [2, 3, 5, 7, 13, 11, 659]⟩, [2, 2, 3, 5, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_90 : (⟨6, ⟨662, 66544192, 66165907, [2, 3, 5, 7, 13, 11, 661]⟩, [2, 331, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_91 : (⟨6, ⟨674, 67752256, 67365289, [2, 3, 5, 7, 13, 11, 673]⟩, [2, 337, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_92 : (⟨6, ⟨678, 68154944, 67765083, [2, 3, 5, 7, 13, 11, 677]⟩, [2, 3, 113, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_93 : (⟨6, ⟨684, 34379488, 34182387, [2, 3, 5, 7, 13, 11, 683]⟩, [2, 2, 3, 3, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_94 : (⟨6, ⟨692, 34782176, 34582181, [2, 3, 5, 7, 13, 11, 691]⟩, [2, 2, 173, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12_95 : (⟨6, ⟨702, 5428544, 5397219, [2, 3, 5, 7, 13, 11, 701]⟩, [2, 3, 3, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_12 : (⟨7, ⟨122, 201344, 199897, [2, 3, 5, 7, 13, 11]⟩, [2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨6, ⟨140, 6996704, 6996395, [2, 3, 5, 7, 13, 11, 139]⟩, [2, 2, 5, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨150, 15000128, 14992275, [2, 3, 5, 7, 13, 11, 149]⟩, [2, 3, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨152, 3800368, 3798043, [2, 3, 5, 7, 13, 11, 151]⟩, [2, 2, 2, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨158, 15805504, 15791863, [2, 3, 5, 7, 13, 11, 157]⟩, [2, 79, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨164, 8204768, 8195777, [2, 3, 5, 7, 13, 11, 163]⟩, [2, 2, 41, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨168, 4203056, 4197837, [2, 3, 5, 7, 13, 11, 167]⟩, [2, 2, 2, 3, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨174, 17416256, 17391039, [2, 3, 5, 7, 13, 11, 173]⟩, [2, 3, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨180, 9010144, 8995365, [2, 3, 5, 7, 13, 11, 179]⟩, [2, 2, 3, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨182, 1401664, 1399279, [2, 3, 5, 7, 13, 11, 181]⟩, [2, 7, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨192, 600886, 599691, [2, 3, 5, 7, 13, 11, 191]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨194, 19429696, 19390009, [2, 3, 5, 7, 13, 11, 193]⟩, [2, 97, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨198, 1802944, 1799073, [2, 3, 5, 7, 13, 11, 197]⟩, [2, 3, 3, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨200, 5008432, 4997425, [2, 3, 5, 7, 13, 11, 199]⟩, [2, 2, 2, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨212, 10620896, 10594541, [2, 3, 5, 7, 13, 11, 211]⟩, [2, 2, 53, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨224, 1403116, 1399279, [2, 3, 5, 7, 13, 11, 223]⟩, [2, 2, 2, 2, 2, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨228, 11426272, 11394129, [2, 3, 5, 7, 13, 11, 227]⟩, [2, 2, 3, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨230, 23053888, 22988155, [2, 3, 5, 7, 13, 11, 229]⟩, [2, 5, 23, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨234, 1804352, 1799073, [2, 3, 5, 7, 13, 11, 233]⟩, [2, 3, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨240, 3007576, 2998455, [2, 3, 5, 7, 13, 11, 239]⟩, [2, 2, 2, 2, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨242, 200512, 199897, [2, 3, 5, 7, 13, 11, 241]⟩, [2, 11, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨252, 12634336, 12593511, [2, 3, 5, 7, 13, 11, 251]⟩, [2, 2, 3, 3, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨258, 25872704, 25786713, [2, 3, 5, 7, 13, 11, 257]⟩, [2, 3, 43, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨264, 601744, 599691, [2, 3, 5, 7, 13, 11, 263]⟩, [2, 2, 2, 3, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨270, 27080768, 26986095, [2, 3, 5, 7, 13, 11, 269]⟩, [2, 3, 3, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨272, 3410264, 3398249, [2, 3, 5, 7, 13, 11, 271]⟩, [2, 2, 2, 2, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨278, 27886144, 27785683, [2, 3, 5, 7, 13, 11, 277]⟩, [2, 139, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨282, 28288832, 28185477, [2, 3, 5, 7, 13, 11, 281]⟩, [2, 3, 47, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨284, 14245088, 14192687, [2, 3, 5, 7, 13, 11, 283]⟩, [2, 2, 71, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨290, 29094208, 28985065, [2, 3, 5, 7, 13, 11, 17]⟩, [2, 5, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨294, 29496896, 29384859, [2, 3, 5, 7, 13, 11, 293]⟩, [2, 3, 7, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨308, 1404832, 1399279, [2, 3, 5, 7, 13, 11, 307]⟩, [2, 2, 7, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨312, 602096, 599691, [2, 3, 5, 7, 13, 11, 311]⟩, [2, 2, 2, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨314, 31510336, 31383829, [2, 3, 5, 7, 13, 11, 313]⟩, [2, 157, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨318, 31913024, 31783623, [2, 3, 5, 7, 13, 11, 317]⟩, [2, 3, 53, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨332, 16661216, 16591451, [2, 3, 5, 7, 13, 11, 331]⟩, [2, 2, 83, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨338, 2609728, 2598661, [2, 3, 5, 7, 13, 11, 337]⟩, [2, 13, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨348, 17466592, 17391039, [2, 3, 5, 7, 13, 11, 347]⟩, [2, 2, 3, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨350, 35134528, 34981975, [2, 3, 5, 7, 13, 11, 349]⟩, [2, 5, 5, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨354, 35537216, 35381769, [2, 3, 5, 7, 13, 11, 353]⟩, [2, 3, 59, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨360, 9035312, 8995365, [2, 3, 5, 7, 13, 11, 359]⟩, [2, 2, 2, 3, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨362, 36342592, 36181357, [2, 3, 5, 7, 13, 11, 19]⟩, [2, 181, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨368, 4618328, 4597631, [2, 3, 5, 7, 13, 11, 367]⟩, [2, 2, 2, 2, 23, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨374, 3413696, 3398249, [2, 3, 5, 7, 13, 11, 373]⟩, [2, 11, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨380, 19077344, 18990215, [2, 3, 5, 7, 13, 11, 379]⟩, [2, 2, 5, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨384, 602459, 599691, [2, 3, 5, 7, 13, 11, 383]⟩, [2, 2, 2, 2, 2, 2, 2, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨390, 3012416, 2998455, [2, 3, 5, 7, 13, 11, 389]⟩, [2, 3, 5, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨398, 39966784, 39779503, [2, 3, 5, 7, 13, 11, 397]⟩, [2, 199, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨402, 40369472, 40179297, [2, 3, 5, 7, 13, 11, 401]⟩, [2, 3, 67, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨410, 41174848, 40978885, [2, 3, 5, 7, 13, 11, 409]⟩, [2, 5, 41, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨420, 21090784, 20989185, [2, 3, 5, 7, 13, 11, 419]⟩, [2, 2, 3, 5, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨422, 42382912, 42178267, [2, 3, 5, 7, 13, 11, 421]⟩, [2, 211, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨432, 5423704, 5397219, [2, 3, 5, 7, 13, 11, 431]⟩, [2, 2, 2, 2, 3, 3, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨434, 43590976, 43377649, [2, 3, 5, 7, 13, 11, 433]⟩, [2, 7, 31, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨440, 1004432, 999485, [2, 3, 5, 7, 13, 11, 439]⟩, [2, 2, 2, 5, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨444, 22298848, 22188567, [2, 3, 5, 7, 13, 11, 443]⟩, [2, 2, 3, 37, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨450, 45201728, 44976825, [2, 3, 5, 7, 13, 11, 449]⟩, [2, 3, 3, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨458, 46007104, 45776413, [2, 3, 5, 7, 13, 11, 457]⟩, [2, 229, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨462, 4219072, 4197837, [2, 3, 5, 7, 13, 11, 461]⟩, [2, 3, 7, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨464, 5826392, 5797013, [2, 3, 5, 7, 13, 11, 463]⟩, [2, 2, 2, 2, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨468, 1808224, 1799073, [2, 3, 5, 7, 13, 11, 467]⟩, [2, 2, 3, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨480, 3013868, 2998455, [2, 3, 5, 7, 13, 11, 479]⟩, [2, 2, 2, 2, 2, 3, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨488, 12256816, 12193717, [2, 3, 5, 7, 13, 11, 487]⟩, [2, 2, 2, 61, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨492, 24714976, 24587331, [2, 3, 5, 7, 13, 11, 491]⟩, [2, 2, 3, 41, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨500, 25117664, 24987125, [2, 3, 5, 7, 13, 11, 499]⟩, [2, 2, 5, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨504, 12659504, 12593511, [2, 3, 5, 7, 13, 11, 503]⟩, [2, 2, 2, 3, 3, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨510, 51242048, 50973735, [2, 3, 5, 7, 13, 11, 509]⟩, [2, 3, 5, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨522, 52450112, 52173117, [2, 3, 5, 7, 13, 11, 521]⟩, [2, 3, 3, 29, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨524, 26325728, 26186507, [2, 3, 5, 7, 13, 11, 523]⟩, [2, 2, 131, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨530, 53255488, 52972705, [2, 3, 5, 7, 13, 11, 23]⟩, [2, 5, 53, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨542, 54463552, 54172087, [2, 3, 5, 7, 13, 11, 541]⟩, [2, 271, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨548, 27533792, 27385889, [2, 3, 5, 7, 13, 11, 547]⟩, [2, 2, 137, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨558, 56074304, 55771263, [2, 3, 5, 7, 13, 11, 557]⟩, [2, 3, 3, 31, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨564, 28339168, 28185477, [2, 3, 5, 7, 13, 11, 563]⟩, [2, 2, 3, 47, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨570, 57282368, 56970645, [2, 3, 5, 7, 13, 11, 569]⟩, [2, 3, 5, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨572, 200992, 199897, [2, 3, 5, 7, 13, 11, 571]⟩, [2, 2, 11, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨578, 58087744, 57770233, [2, 3, 5, 7, 13, 11, 577]⟩, [2, 17, 17, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨588, 29547232, 29384859, [2, 3, 5, 7, 13, 11, 587]⟩, [2, 2, 3, 7, 7, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨594, 5427136, 5397219, [2, 3, 5, 7, 13, 11, 593]⟩, [2, 3, 3, 3, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨600, 15075632, 14992275, [2, 3, 5, 7, 13, 11, 599]⟩, [2, 2, 2, 3, 5, 5, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨602, 60503872, 60168997, [2, 3, 5, 7, 13, 11, 601]⟩, [2, 7, 43, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨608, 3819244, 3798043, [2, 3, 5, 7, 13, 11, 607]⟩, [2, 2, 2, 2, 2, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨614, 61711936, 61368379, [2, 3, 5, 7, 13, 11, 613]⟩, [2, 307, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨618, 62114624, 61768173, [2, 3, 5, 7, 13, 11, 617]⟩, [2, 3, 103, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨620, 31157984, 30984035, [2, 3, 5, 7, 13, 11, 619]⟩, [2, 2, 5, 31, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨632, 15881008, 15791863, [2, 3, 5, 7, 13, 11, 631]⟩, [2, 2, 2, 79, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨642, 64530752, 64166937, [2, 3, 5, 7, 13, 11, 641]⟩, [2, 3, 107, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨644, 32366048, 32183417, [2, 3, 5, 7, 13, 11, 643]⟩, [2, 2, 7, 23, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨648, 16283696, 16191657, [2, 3, 5, 7, 13, 11, 647]⟩, [2, 2, 2, 3, 3, 3, 3, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨654, 65738816, 65366319, [2, 3, 5, 7, 13, 11, 653]⟩, [2, 3, 109, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨660, 3015584, 2998455, [2, 3, 5, 7, 13, 11, 659]⟩, [2, 2, 3, 5, 11, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨662, 66544192, 66165907, [2, 3, 5, 7, 13, 11, 661]⟩, [2, 331, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨674, 67752256, 67365289, [2, 3, 5, 7, 13, 11, 673]⟩, [2, 337, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨678, 68154944, 67765083, [2, 3, 5, 7, 13, 11, 677]⟩, [2, 3, 113, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨684, 34379488, 34182387, [2, 3, 5, 7, 13, 11, 683]⟩, [2, 2, 3, 3, 19, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨692, 34782176, 34582181, [2, 3, 5, 7, 13, 11, 691]⟩, [2, 2, 173, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨6, ⟨702, 5428544, 5397219, [2, 3, 5, 7, 13, 11, 701]⟩, [2, 3, 3, 3, 13, 2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_12_0_0_0_1_12_0
    · exact page_14_12_0_0_0_1_12_1
    · exact page_14_12_0_0_0_1_12_2
    · exact page_14_12_0_0_0_1_12_3
    · exact page_14_12_0_0_0_1_12_4
    · exact page_14_12_0_0_0_1_12_5
    · exact page_14_12_0_0_0_1_12_6
    · exact page_14_12_0_0_0_1_12_7
    · exact page_14_12_0_0_0_1_12_8
    · exact page_14_12_0_0_0_1_12_9
    · exact page_14_12_0_0_0_1_12_10
    · exact page_14_12_0_0_0_1_12_11
    · exact page_14_12_0_0_0_1_12_12
    · exact page_14_12_0_0_0_1_12_13
    · exact page_14_12_0_0_0_1_12_14
    · exact page_14_12_0_0_0_1_12_15
    · exact page_14_12_0_0_0_1_12_16
    · exact page_14_12_0_0_0_1_12_17
    · exact page_14_12_0_0_0_1_12_18
    · exact page_14_12_0_0_0_1_12_19
    · exact page_14_12_0_0_0_1_12_20
    · exact page_14_12_0_0_0_1_12_21
    · exact page_14_12_0_0_0_1_12_22
    · exact page_14_12_0_0_0_1_12_23
    · exact page_14_12_0_0_0_1_12_24
    · exact page_14_12_0_0_0_1_12_25
    · exact page_14_12_0_0_0_1_12_26
    · exact page_14_12_0_0_0_1_12_27
    · exact page_14_12_0_0_0_1_12_28
    · exact page_14_12_0_0_0_1_12_29
    · exact page_14_12_0_0_0_1_12_30
    · exact page_14_12_0_0_0_1_12_31
    · exact page_14_12_0_0_0_1_12_32
    · exact page_14_12_0_0_0_1_12_33
    · exact page_14_12_0_0_0_1_12_34
    · exact page_14_12_0_0_0_1_12_35
    · exact page_14_12_0_0_0_1_12_36
    · exact page_14_12_0_0_0_1_12_37
    · exact page_14_12_0_0_0_1_12_38
    · exact page_14_12_0_0_0_1_12_39
    · exact page_14_12_0_0_0_1_12_40
    · exact page_14_12_0_0_0_1_12_41
    · exact page_14_12_0_0_0_1_12_42
    · exact page_14_12_0_0_0_1_12_43
    · exact page_14_12_0_0_0_1_12_44
    · exact page_14_12_0_0_0_1_12_45
    · exact page_14_12_0_0_0_1_12_46
    · exact page_14_12_0_0_0_1_12_47
    · exact page_14_12_0_0_0_1_12_48
    · exact page_14_12_0_0_0_1_12_49
    · exact page_14_12_0_0_0_1_12_50
    · exact page_14_12_0_0_0_1_12_51
    · exact page_14_12_0_0_0_1_12_52
    · exact page_14_12_0_0_0_1_12_53
    · exact page_14_12_0_0_0_1_12_54
    · exact page_14_12_0_0_0_1_12_55
    · exact page_14_12_0_0_0_1_12_56
    · exact page_14_12_0_0_0_1_12_57
    · exact page_14_12_0_0_0_1_12_58
    · exact page_14_12_0_0_0_1_12_59
    · exact page_14_12_0_0_0_1_12_60
    · exact page_14_12_0_0_0_1_12_61
    · exact page_14_12_0_0_0_1_12_62
    · exact page_14_12_0_0_0_1_12_63
    · exact page_14_12_0_0_0_1_12_64
    · exact page_14_12_0_0_0_1_12_65
    · exact page_14_12_0_0_0_1_12_66
    · exact page_14_12_0_0_0_1_12_67
    · exact page_14_12_0_0_0_1_12_68
    · exact page_14_12_0_0_0_1_12_69
    · exact page_14_12_0_0_0_1_12_70
    · exact page_14_12_0_0_0_1_12_71
    · exact page_14_12_0_0_0_1_12_72
    · exact page_14_12_0_0_0_1_12_73
    · exact page_14_12_0_0_0_1_12_74
    · exact page_14_12_0_0_0_1_12_75
    · exact page_14_12_0_0_0_1_12_76
    · exact page_14_12_0_0_0_1_12_77
    · exact page_14_12_0_0_0_1_12_78
    · exact page_14_12_0_0_0_1_12_79
    · exact page_14_12_0_0_0_1_12_80
    · exact page_14_12_0_0_0_1_12_81
    · exact page_14_12_0_0_0_1_12_82
    · exact page_14_12_0_0_0_1_12_83
    · exact page_14_12_0_0_0_1_12_84
    · exact page_14_12_0_0_0_1_12_85
    · exact page_14_12_0_0_0_1_12_86
    · exact page_14_12_0_0_0_1_12_87
    · exact page_14_12_0_0_0_1_12_88
    · exact page_14_12_0_0_0_1_12_89
    · exact page_14_12_0_0_0_1_12_90
    · exact page_14_12_0_0_0_1_12_91
    · exact page_14_12_0_0_0_1_12_92
    · exact page_14_12_0_0_0_1_12_93
    · exact page_14_12_0_0_0_1_12_94
    · exact page_14_12_0_0_0_1_12_95

theorem page_14_12_0_0_0_1_13 : (⟨7, ⟨128, 3302, 3277, [2, 3, 5, 7, 13, 127]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_14 : (⟨7, ⟨132, 108992, 108141, [2, 3, 5, 7, 13, 131]⟩, [2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_15 : (⟨7, ⟨138, 227968, 226113, [2, 3, 5, 7, 13, 137]⟩, [2, 3, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_16 : (⟨7, ⟨140, 115648, 114695, [2, 3, 5, 7, 13, 139]⟩, [2, 2, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_17 : (⟨7, ⟨150, 247936, 245775, [2, 3, 5, 7, 13, 149]⟩, [2, 3, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_18 : (⟨7, ⟨152, 62816, 62263, [2, 3, 5, 7, 13, 151]⟩, [2, 2, 2, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_19 : (⟨7, ⟨158, 261248, 258883, [2, 3, 5, 7, 13, 157]⟩, [2, 79, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_20 : (⟨7, ⟨164, 135616, 134357, [2, 3, 5, 7, 13, 163]⟩, [2, 2, 41, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_21 : (⟨7, ⟨168, 69472, 68817, [2, 3, 5, 7, 13, 167]⟩, [2, 2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_22 : (⟨7, ⟨174, 287872, 285099, [2, 3, 5, 7, 13, 173]⟩, [2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_23 : (⟨7, ⟨180, 148928, 147465, [2, 3, 5, 7, 13, 179]⟩, [2, 2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_24 : (⟨7, ⟨182, 23168, 22939, [2, 3, 5, 7, 13, 181]⟩, [2, 7, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_25 : (⟨7, ⟨192, 9932, 9831, [2, 3, 5, 7, 13, 191]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_26 : (⟨7, ⟨194, 321152, 317869, [2, 3, 5, 7, 13, 193]⟩, [2, 97, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_27 : (⟨7, ⟨198, 327808, 324423, [2, 3, 5, 7, 13, 197]⟩, [2, 3, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_28 : (⟨7, ⟨200, 82784, 81925, [2, 3, 5, 7, 13, 199]⟩, [2, 2, 2, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_29 : (⟨7, ⟨212, 175552, 173681, [2, 3, 5, 7, 13, 211]⟩, [2, 2, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_30 : (⟨7, ⟨224, 23192, 22939, [2, 3, 5, 7, 13, 223]⟩, [2, 2, 2, 2, 2, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_31 : (⟨7, ⟨228, 188864, 186789, [2, 3, 5, 7, 13, 227]⟩, [2, 2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_32 : (⟨7, ⟨230, 381056, 376855, [2, 3, 5, 7, 13, 229]⟩, [2, 5, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_33 : (⟨7, ⟨234, 29824, 29493, [2, 3, 5, 7, 13, 233]⟩, [2, 3, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_34 : (⟨7, ⟨240, 49712, 49155, [2, 3, 5, 7, 13, 239]⟩, [2, 2, 2, 2, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_35 : (⟨7, ⟨242, 401024, 396517, [2, 3, 5, 7, 13, 241]⟩, [2, 11, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_36 : (⟨7, ⟨252, 208832, 206451, [2, 3, 5, 7, 13, 251]⟩, [2, 2, 3, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_37 : (⟨7, ⟨258, 427648, 422733, [2, 3, 5, 7, 13, 257]⟩, [2, 3, 43, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_38 : (⟨7, ⟨264, 109408, 108141, [2, 3, 5, 7, 13, 263]⟩, [2, 2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_39 : (⟨7, ⟨270, 447616, 442395, [2, 3, 5, 7, 13, 269]⟩, [2, 3, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_40 : (⟨7, ⟨272, 56368, 55709, [2, 3, 5, 7, 13, 271]⟩, [2, 2, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_41 : (⟨7, ⟨278, 460928, 455503, [2, 3, 5, 7, 13, 277]⟩, [2, 139, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_42 : (⟨7, ⟨282, 467584, 462057, [2, 3, 5, 7, 13, 281]⟩, [2, 3, 47, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_43 : (⟨7, ⟨284, 235456, 232667, [2, 3, 5, 7, 13, 283]⟩, [2, 2, 71, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_44 : (⟨7, ⟨290, 480896, 475165, [2, 3, 5, 7, 13, 17]⟩, [2, 5, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_45 : (⟨7, ⟨294, 487552, 481719, [2, 3, 5, 7, 13, 293]⟩, [2, 3, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_46 : (⟨7, ⟨308, 255424, 252329, [2, 3, 5, 7, 13, 307]⟩, [2, 2, 7, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_47 : (⟨7, ⟨312, 9952, 9831, [2, 3, 5, 7, 13, 311]⟩, [2, 2, 2, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_48 : (⟨7, ⟨314, 520832, 514489, [2, 3, 5, 7, 13, 313]⟩, [2, 157, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_49 : (⟨7, ⟨318, 527488, 521043, [2, 3, 5, 7, 13, 317]⟩, [2, 3, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_50 : (⟨7, ⟨332, 275392, 271991, [2, 3, 5, 7, 13, 331]⟩, [2, 2, 83, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_51 : (⟨7, ⟨338, 43136, 42601, [2, 3, 5, 7, 13, 337]⟩, [2, 13, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_52 : (⟨7, ⟨348, 288704, 285099, [2, 3, 5, 7, 13, 347]⟩, [2, 2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_53 : (⟨7, ⟨350, 580736, 573475, [2, 3, 5, 7, 13, 349]⟩, [2, 5, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_54 : (⟨7, ⟨354, 587392, 580029, [2, 3, 5, 7, 13, 353]⟩, [2, 3, 59, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_55 : (⟨7, ⟨360, 149344, 147465, [2, 3, 5, 7, 13, 359]⟩, [2, 2, 2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_56 : (⟨7, ⟨362, 600704, 593137, [2, 3, 5, 7, 13, 19]⟩, [2, 181, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_57 : (⟨7, ⟨368, 76336, 75371, [2, 3, 5, 7, 13, 367]⟩, [2, 2, 2, 2, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_58 : (⟨7, ⟨374, 620672, 612799, [2, 3, 5, 7, 13, 373]⟩, [2, 11, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_59 : (⟨7, ⟨380, 315328, 311315, [2, 3, 5, 7, 13, 379]⟩, [2, 2, 5, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_60 : (⟨7, ⟨384, 9958, 9831, [2, 3, 5, 7, 13, 383]⟩, [2, 2, 2, 2, 2, 2, 2, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_61 : (⟨7, ⟨390, 49792, 49155, [2, 3, 5, 7, 13, 389]⟩, [2, 3, 5, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_62 : (⟨7, ⟨398, 660608, 652123, [2, 3, 5, 7, 13, 397]⟩, [2, 199, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_63 : (⟨7, ⟨402, 667264, 658677, [2, 3, 5, 7, 13, 401]⟩, [2, 3, 67, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_64 : (⟨7, ⟨410, 680576, 671785, [2, 3, 5, 7, 13, 409]⟩, [2, 5, 41, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_65 : (⟨7, ⟨420, 348608, 344085, [2, 3, 5, 7, 13, 419]⟩, [2, 2, 3, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1_66 : (⟨7, ⟨422, 700544, 691447, [2, 3, 5, 7, 13, 421]⟩, [2, 211, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_1 : (⟨8, ⟨14, 3328, 3277, [2, 3, 5, 7, 13]⟩, [2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨7, ⟨68, 55744, 55709, [2, 3, 5, 7, 13, 67]⟩, [2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨72, 29536, 29493, [2, 3, 5, 7, 13, 71]⟩, [2, 2, 2, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨74, 121472, 121249, [2, 3, 5, 7, 13, 73]⟩, [2, 37, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨80, 16432, 16385, [2, 3, 5, 7, 13, 79]⟩, [2, 2, 2, 2, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨84, 69056, 68817, [2, 3, 5, 7, 13, 83]⟩, [2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨90, 148096, 147465, [2, 3, 5, 7, 13, 89]⟩, [2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨98, 161408, 160573, [2, 3, 5, 7, 13, 97]⟩, [2, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨102, 168064, 167127, [2, 3, 5, 7, 13, 101]⟩, [2, 3, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨104, 3296, 3277, [2, 3, 5, 7, 13, 103]⟩, [2, 2, 2, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨108, 89024, 88479, [2, 3, 5, 7, 13, 107]⟩, [2, 2, 3, 3, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨110, 181376, 180235, [2, 3, 5, 7, 13, 109]⟩, [2, 5, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨114, 1664, 1653, [2, 3, 5, 7, 13, 113]⟩, [2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨122, 201344, 199897, [2, 3, 5, 7, 13, 11]⟩, [2, 61, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨128, 3302, 3277, [2, 3, 5, 7, 13, 127]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨132, 108992, 108141, [2, 3, 5, 7, 13, 131]⟩, [2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨138, 227968, 226113, [2, 3, 5, 7, 13, 137]⟩, [2, 3, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨140, 115648, 114695, [2, 3, 5, 7, 13, 139]⟩, [2, 2, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨150, 247936, 245775, [2, 3, 5, 7, 13, 149]⟩, [2, 3, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨152, 62816, 62263, [2, 3, 5, 7, 13, 151]⟩, [2, 2, 2, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨158, 261248, 258883, [2, 3, 5, 7, 13, 157]⟩, [2, 79, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨164, 135616, 134357, [2, 3, 5, 7, 13, 163]⟩, [2, 2, 41, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨168, 69472, 68817, [2, 3, 5, 7, 13, 167]⟩, [2, 2, 2, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨174, 287872, 285099, [2, 3, 5, 7, 13, 173]⟩, [2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨180, 148928, 147465, [2, 3, 5, 7, 13, 179]⟩, [2, 2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨182, 23168, 22939, [2, 3, 5, 7, 13, 181]⟩, [2, 7, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨192, 9932, 9831, [2, 3, 5, 7, 13, 191]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨194, 321152, 317869, [2, 3, 5, 7, 13, 193]⟩, [2, 97, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨198, 327808, 324423, [2, 3, 5, 7, 13, 197]⟩, [2, 3, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨200, 82784, 81925, [2, 3, 5, 7, 13, 199]⟩, [2, 2, 2, 5, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨212, 175552, 173681, [2, 3, 5, 7, 13, 211]⟩, [2, 2, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨224, 23192, 22939, [2, 3, 5, 7, 13, 223]⟩, [2, 2, 2, 2, 2, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨228, 188864, 186789, [2, 3, 5, 7, 13, 227]⟩, [2, 2, 3, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨230, 381056, 376855, [2, 3, 5, 7, 13, 229]⟩, [2, 5, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨234, 29824, 29493, [2, 3, 5, 7, 13, 233]⟩, [2, 3, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨240, 49712, 49155, [2, 3, 5, 7, 13, 239]⟩, [2, 2, 2, 2, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨242, 401024, 396517, [2, 3, 5, 7, 13, 241]⟩, [2, 11, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨252, 208832, 206451, [2, 3, 5, 7, 13, 251]⟩, [2, 2, 3, 3, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨258, 427648, 422733, [2, 3, 5, 7, 13, 257]⟩, [2, 3, 43, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨264, 109408, 108141, [2, 3, 5, 7, 13, 263]⟩, [2, 2, 2, 3, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨270, 447616, 442395, [2, 3, 5, 7, 13, 269]⟩, [2, 3, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨272, 56368, 55709, [2, 3, 5, 7, 13, 271]⟩, [2, 2, 2, 2, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨278, 460928, 455503, [2, 3, 5, 7, 13, 277]⟩, [2, 139, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨282, 467584, 462057, [2, 3, 5, 7, 13, 281]⟩, [2, 3, 47, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨284, 235456, 232667, [2, 3, 5, 7, 13, 283]⟩, [2, 2, 71, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨290, 480896, 475165, [2, 3, 5, 7, 13, 17]⟩, [2, 5, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨294, 487552, 481719, [2, 3, 5, 7, 13, 293]⟩, [2, 3, 7, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨308, 255424, 252329, [2, 3, 5, 7, 13, 307]⟩, [2, 2, 7, 11, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨312, 9952, 9831, [2, 3, 5, 7, 13, 311]⟩, [2, 2, 2, 3, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨314, 520832, 514489, [2, 3, 5, 7, 13, 313]⟩, [2, 157, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨318, 527488, 521043, [2, 3, 5, 7, 13, 317]⟩, [2, 3, 53, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨332, 275392, 271991, [2, 3, 5, 7, 13, 331]⟩, [2, 2, 83, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨338, 43136, 42601, [2, 3, 5, 7, 13, 337]⟩, [2, 13, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨348, 288704, 285099, [2, 3, 5, 7, 13, 347]⟩, [2, 2, 3, 29, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨350, 580736, 573475, [2, 3, 5, 7, 13, 349]⟩, [2, 5, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨354, 587392, 580029, [2, 3, 5, 7, 13, 353]⟩, [2, 3, 59, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨360, 149344, 147465, [2, 3, 5, 7, 13, 359]⟩, [2, 2, 2, 3, 3, 5, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨362, 600704, 593137, [2, 3, 5, 7, 13, 19]⟩, [2, 181, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨368, 76336, 75371, [2, 3, 5, 7, 13, 367]⟩, [2, 2, 2, 2, 23, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨374, 620672, 612799, [2, 3, 5, 7, 13, 373]⟩, [2, 11, 17, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨380, 315328, 311315, [2, 3, 5, 7, 13, 379]⟩, [2, 2, 5, 19, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨384, 9958, 9831, [2, 3, 5, 7, 13, 383]⟩, [2, 2, 2, 2, 2, 2, 2, 3, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨390, 49792, 49155, [2, 3, 5, 7, 13, 389]⟩, [2, 3, 5, 13, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨398, 660608, 652123, [2, 3, 5, 7, 13, 397]⟩, [2, 199, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨402, 667264, 658677, [2, 3, 5, 7, 13, 401]⟩, [2, 3, 67, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨410, 680576, 671785, [2, 3, 5, 7, 13, 409]⟩, [2, 5, 41, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨420, 348608, 344085, [2, 3, 5, 7, 13, 419]⟩, [2, 2, 3, 5, 7, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨7, ⟨422, 700544, 691447, [2, 3, 5, 7, 13, 421]⟩, [2, 211, 2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_12_0_0_0_1_0
    · exact page_14_12_0_0_0_1_1
    · exact page_14_12_0_0_0_1_2
    · exact page_14_12_0_0_0_1_3
    · exact page_14_12_0_0_0_1_4
    · exact page_14_12_0_0_0_1_5
    · exact page_14_12_0_0_0_1_6
    · exact page_14_12_0_0_0_1_7
    · exact page_14_12_0_0_0_1_8
    · exact page_14_12_0_0_0_1_9
    · exact page_14_12_0_0_0_1_10
    · exact page_14_12_0_0_0_1_11
    · exact page_14_12_0_0_0_1_12
    · exact page_14_12_0_0_0_1_13
    · exact page_14_12_0_0_0_1_14
    · exact page_14_12_0_0_0_1_15
    · exact page_14_12_0_0_0_1_16
    · exact page_14_12_0_0_0_1_17
    · exact page_14_12_0_0_0_1_18
    · exact page_14_12_0_0_0_1_19
    · exact page_14_12_0_0_0_1_20
    · exact page_14_12_0_0_0_1_21
    · exact page_14_12_0_0_0_1_22
    · exact page_14_12_0_0_0_1_23
    · exact page_14_12_0_0_0_1_24
    · exact page_14_12_0_0_0_1_25
    · exact page_14_12_0_0_0_1_26
    · exact page_14_12_0_0_0_1_27
    · exact page_14_12_0_0_0_1_28
    · exact page_14_12_0_0_0_1_29
    · exact page_14_12_0_0_0_1_30
    · exact page_14_12_0_0_0_1_31
    · exact page_14_12_0_0_0_1_32
    · exact page_14_12_0_0_0_1_33
    · exact page_14_12_0_0_0_1_34
    · exact page_14_12_0_0_0_1_35
    · exact page_14_12_0_0_0_1_36
    · exact page_14_12_0_0_0_1_37
    · exact page_14_12_0_0_0_1_38
    · exact page_14_12_0_0_0_1_39
    · exact page_14_12_0_0_0_1_40
    · exact page_14_12_0_0_0_1_41
    · exact page_14_12_0_0_0_1_42
    · exact page_14_12_0_0_0_1_43
    · exact page_14_12_0_0_0_1_44
    · exact page_14_12_0_0_0_1_45
    · exact page_14_12_0_0_0_1_46
    · exact page_14_12_0_0_0_1_47
    · exact page_14_12_0_0_0_1_48
    · exact page_14_12_0_0_0_1_49
    · exact page_14_12_0_0_0_1_50
    · exact page_14_12_0_0_0_1_51
    · exact page_14_12_0_0_0_1_52
    · exact page_14_12_0_0_0_1_53
    · exact page_14_12_0_0_0_1_54
    · exact page_14_12_0_0_0_1_55
    · exact page_14_12_0_0_0_1_56
    · exact page_14_12_0_0_0_1_57
    · exact page_14_12_0_0_0_1_58
    · exact page_14_12_0_0_0_1_59
    · exact page_14_12_0_0_0_1_60
    · exact page_14_12_0_0_0_1_61
    · exact page_14_12_0_0_0_1_62
    · exact page_14_12_0_0_0_1_63
    · exact page_14_12_0_0_0_1_64
    · exact page_14_12_0_0_0_1_65
    · exact page_14_12_0_0_0_1_66

theorem page_14_12_0_0_0_2 : (⟨8, ⟨18, 30464, 29493, [2, 3, 5, 7, 17]⟩, [2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_3 : (⟨8, ⟨20, 17024, 16385, [2, 3, 5, 7, 19]⟩, [2, 2, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_4 : (⟨8, ⟨24, 10304, 9831, [2, 3, 5, 7, 23]⟩, [2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_5 : (⟨8, ⟨30, 1792, 1695, [2, 3, 5, 7, 29]⟩, [2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_6 : (⟨8, ⟨32, 3472, 3277, [2, 3, 5, 7, 31]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_7 : (⟨8, ⟨38, 66304, 62263, [2, 3, 5, 7, 37]⟩, [2, 19, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_8 : (⟨8, ⟨42, 10496, 9831, [2, 3, 5, 7, 41]⟩, [2, 3, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_9 : (⟨8, ⟨44, 38528, 36047, [2, 3, 5, 7, 43]⟩, [2, 2, 11, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_10 : (⟨8, ⟨48, 10528, 9831, [2, 3, 5, 7, 47]⟩, [2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_11 : (⟨8, ⟨54, 94976, 88479, [2, 3, 5, 7, 53]⟩, [2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_12 : (⟨8, ⟨60, 52864, 49155, [2, 3, 5, 7, 59]⟩, [2, 2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_13 : (⟨8, ⟨62, 109312, 101587, [2, 3, 5, 7, 61]⟩, [2, 31, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_14 : (⟨8, ⟨68, 60032, 55709, [2, 3, 5, 7, 67]⟩, [2, 2, 17, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_15 : (⟨8, ⟨72, 31808, 29493, [2, 3, 5, 7, 71]⟩, [2, 2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_16 : (⟨8, ⟨74, 130816, 121249, [2, 3, 5, 7, 73]⟩, [2, 37, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_17 : (⟨8, ⟨80, 17696, 16385, [2, 3, 5, 7, 79]⟩, [2, 2, 2, 2, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0_18 : (⟨8, ⟨84, 10624, 9831, [2, 3, 5, 7, 83]⟩, [2, 2, 3, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_0 : (⟨9, ⟨8, 3584, 3277, [2, 3, 5, 7]⟩, [2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨8, ⟨12, 9856, 9831, [2, 3, 5, 7, 11]⟩, [2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨14, 3328, 3277, [2, 3, 5, 7, 13]⟩, [2, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨18, 30464, 29493, [2, 3, 5, 7, 17]⟩, [2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨20, 17024, 16385, [2, 3, 5, 7, 19]⟩, [2, 2, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨24, 10304, 9831, [2, 3, 5, 7, 23]⟩, [2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨30, 1792, 1695, [2, 3, 5, 7, 29]⟩, [2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨32, 3472, 3277, [2, 3, 5, 7, 31]⟩, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨38, 66304, 62263, [2, 3, 5, 7, 37]⟩, [2, 19, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨42, 10496, 9831, [2, 3, 5, 7, 41]⟩, [2, 3, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨44, 38528, 36047, [2, 3, 5, 7, 43]⟩, [2, 2, 11, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨48, 10528, 9831, [2, 3, 5, 7, 47]⟩, [2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨54, 94976, 88479, [2, 3, 5, 7, 53]⟩, [2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨60, 52864, 49155, [2, 3, 5, 7, 59]⟩, [2, 2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨62, 109312, 101587, [2, 3, 5, 7, 61]⟩, [2, 31, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨68, 60032, 55709, [2, 3, 5, 7, 67]⟩, [2, 2, 17, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨72, 31808, 29493, [2, 3, 5, 7, 71]⟩, [2, 2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨74, 130816, 121249, [2, 3, 5, 7, 73]⟩, [2, 37, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨80, 17696, 16385, [2, 3, 5, 7, 79]⟩, [2, 2, 2, 2, 5, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨8, ⟨84, 10624, 9831, [2, 3, 5, 7, 83]⟩, [2, 2, 3, 7, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_12_0_0_0_0
    · exact page_14_12_0_0_0_1
    · exact page_14_12_0_0_0_2
    · exact page_14_12_0_0_0_3
    · exact page_14_12_0_0_0_4
    · exact page_14_12_0_0_0_5
    · exact page_14_12_0_0_0_6
    · exact page_14_12_0_0_0_7
    · exact page_14_12_0_0_0_8
    · exact page_14_12_0_0_0_9
    · exact page_14_12_0_0_0_10
    · exact page_14_12_0_0_0_11
    · exact page_14_12_0_0_0_12
    · exact page_14_12_0_0_0_13
    · exact page_14_12_0_0_0_14
    · exact page_14_12_0_0_0_15
    · exact page_14_12_0_0_0_16
    · exact page_14_12_0_0_0_17
    · exact page_14_12_0_0_0_18

theorem page_14_12_0_0_1 : (⟨9, ⟨12, 11264, 9831, [2, 3, 5, 11]⟩, [2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_2 : (⟨9, ⟨14, 26624, 22939, [2, 3, 5, 13]⟩, [2, 7, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_3 : (⟨9, ⟨18, 34816, 29493, [2, 3, 5, 17]⟩, [2, 3, 3, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_4 : (⟨9, ⟨20, 19456, 16385, [2, 3, 5, 19]⟩, [2, 2, 5, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_5 : (⟨9, ⟨24, 11776, 9831, [2, 3, 5, 23]⟩, [2, 2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_6 : (⟨9, ⟨30, 2048, 1695, [2, 3, 5, 29]⟩, [2, 3, 5, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_7 : (⟨9, ⟨32, 3968, 3277, [2, 3, 5, 31]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0_8 : (⟨9, ⟨38, 75776, 62263, [2, 3, 5, 37]⟩, [2, 19, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_0 : (⟨10, ⟨6, 4096, 3277, [2, 3, 5]⟩, [2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨9, ⟨8, 3584, 3277, [2, 3, 5, 7]⟩, [2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨12, 11264, 9831, [2, 3, 5, 11]⟩, [2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨14, 26624, 22939, [2, 3, 5, 13]⟩, [2, 7, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨18, 34816, 29493, [2, 3, 5, 17]⟩, [2, 3, 3, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨20, 19456, 16385, [2, 3, 5, 19]⟩, [2, 2, 5, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨24, 11776, 9831, [2, 3, 5, 23]⟩, [2, 2, 2, 3, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨30, 2048, 1695, [2, 3, 5, 29]⟩, [2, 3, 5, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨32, 3968, 3277, [2, 3, 5, 31]⟩, [2, 2, 2, 2, 2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨9, ⟨38, 75776, 62263, [2, 3, 5, 37]⟩, [2, 19, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_12_0_0_0
    · exact page_14_12_0_0_1
    · exact page_14_12_0_0_2
    · exact page_14_12_0_0_3
    · exact page_14_12_0_0_4
    · exact page_14_12_0_0_5
    · exact page_14_12_0_0_6
    · exact page_14_12_0_0_7
    · exact page_14_12_0_0_8

theorem page_14_12_0_1 : (⟨10, ⟨8, 21504, 16385, [2, 3, 7]⟩, [2, 2, 2, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_2 : (⟨10, ⟨12, 22528, 16385, [2, 3, 11]⟩, [2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_3 : (⟨10, ⟨14, 159744, 114695, [2, 3, 13]⟩, [2, 7, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_4 : (⟨10, ⟨18, 69632, 49155, [2, 3, 17]⟩, [2, 3, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_5 : (⟨10, ⟨20, 116736, 81925, [2, 3, 19]⟩, [2, 2, 5, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0_6 : (⟨10, ⟨24, 23552, 16385, [2, 3, 23]⟩, [2, 2, 2, 3, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_0 : (⟨11, ⟨4, 24576, 16385, [2, 3]⟩, [2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨10, ⟨6, 4096, 3277, [2, 3, 5]⟩, [2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨8, 21504, 16385, [2, 3, 7]⟩, [2, 2, 2, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨12, 22528, 16385, [2, 3, 11]⟩, [2, 2, 3, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨14, 159744, 114695, [2, 3, 13]⟩, [2, 7, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨18, 69632, 49155, [2, 3, 17]⟩, [2, 3, 3, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨20, 116736, 81925, [2, 3, 19]⟩, [2, 2, 5, 2, 2, 5, 29, 113]⟩,
    ⟨10, ⟨24, 23552, 16385, [2, 3, 23]⟩, [2, 2, 2, 3, 2, 2, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_12_0_0
    · exact page_14_12_0_1
    · exact page_14_12_0_2
    · exact page_14_12_0_3
    · exact page_14_12_0_4
    · exact page_14_12_0_5
    · exact page_14_12_0_6

theorem page_14_12_1 : (⟨11, ⟨6, 16384, 9831, [2, 5]⟩, [2, 3, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_2 : (⟨11, ⟨8, 28672, 16385, [2, 7]⟩, [2, 2, 2, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_3 : (⟨11, ⟨10, 147456, 81925, [2, 3]⟩, [2, 5, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_4 : (⟨11, ⟨12, 90112, 49155, [2, 11]⟩, [2, 2, 3, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12_5 : (⟨11, ⟨14, 212992, 114695, [2, 13]⟩, [2, 7, 5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  decide +kernel

theorem page_14_12 : (⟨12, ⟨2, 32768, 16385, [2]⟩, [5, 29, 113]⟩ : FixedPage).check 100000 = true := by
  apply FixedPage.check_of_children (pages := [
    ⟨11, ⟨4, 24576, 16385, [2, 3]⟩, [2, 2, 5, 29, 113]⟩,
    ⟨11, ⟨6, 16384, 9831, [2, 5]⟩, [2, 3, 5, 29, 113]⟩,
    ⟨11, ⟨8, 28672, 16385, [2, 7]⟩, [2, 2, 2, 5, 29, 113]⟩,
    ⟨11, ⟨10, 147456, 81925, [2, 3]⟩, [2, 5, 5, 29, 113]⟩,
    ⟨11, ⟨12, 90112, 49155, [2, 11]⟩, [2, 2, 3, 5, 29, 113]⟩,
    ⟨11, ⟨14, 212992, 114695, [2, 13]⟩, [2, 7, 5, 29, 113]⟩])
  · decide +kernel
  · intro page hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact page_14_12_0
    · exact page_14_12_1
    · exact page_14_12_2
    · exact page_14_12_3
    · exact page_14_12_4
    · exact page_14_12_5

end OMA.ComponentSearch

/- The smaller odd-count rows at dyadic exponent fourteen. CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

theorem check14_0 : fixedDecision 14 0 = true := by decide +kernel
theorem check14_1 : fixedDecision 14 1 = true := by decide +kernel
theorem check14_2 : fixedDecision 14 2 = true := by decide +kernel
theorem check14_3 : fixedDecision 14 3 = true := by decide +kernel
theorem check14_4 : fixedDecision 14 4 = true := by decide +kernel
theorem check14_5 : fixedDecision 14 5 = true := by decide +kernel
theorem check14_6 : fixedDecision 14 6 = true := by decide +kernel
theorem check14_7 : fixedDecision 14 7 = true := by decide +kernel
theorem check14_8 : fixedDecision 14 8 = true := by decide +kernel
theorem check14_9 : fixedDecision 14 9 = true := by decide +kernel
theorem check14_10 : fixedDecision 14 10 = true := by decide +kernel
theorem check14_13 : fixedDecision 14 13 = true := by decide +kernel
theorem check14_14 : fixedDecision 14 14 = true := by decide +kernel
theorem check14_15 : fixedDecision 14 15 = true := by decide +kernel

end OMA.ComponentSearch

/- Additional fixed dyadic exclusions. CurioSAI Lab, Codex gpt-6.2-sol. -/
namespace OMA.ComponentSearch

set_option maxHeartbeats 0
set_option maxRecDepth 2000000
theorem check15_0 : fixedDecision 15 0 = true := by decide +kernel
theorem check15_1 : fixedDecision 15 1 = true := by decide +kernel
theorem check15_2 : fixedDecision 15 2 = true := by decide +kernel
theorem check15_3 : fixedDecision 15 3 = true := by decide +kernel
theorem check15_4 : fixedDecision 15 4 = true := by decide +kernel
theorem check15_5 : fixedDecision 15 5 = true := by decide +kernel
theorem check15_6 : fixedDecision 15 6 = true := by decide +kernel
theorem check15_7 : fixedDecision 15 7 = true := by decide +kernel
theorem check15_8 : fixedDecision 15 8 = true := by decide +kernel
theorem check15_9 : fixedDecision 15 9 = true := by decide +kernel
theorem check15_10 : fixedDecision 15 10 = true := by decide +kernel
theorem check15_11 : fixedDecision 15 11 = true := by decide +kernel
theorem check15_12 : fixedDecision 15 12 = true := by decide +kernel
theorem check15_13 : fixedDecision 15 13 = true := by decide +kernel
theorem check15_14 : fixedDecision 15 14 = true := by decide +kernel
theorem check15_15 : fixedDecision 15 15 = true := by decide +kernel
theorem check15_16 : fixedDecision 15 16 = true := by decide +kernel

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

theorem check17_0 : fixedDecision 17 0 = true := by decide +kernel
theorem check17_1 : fixedDecision 17 1 = true := by decide +kernel
theorem check17_2 : fixedDecision 17 2 = true := by decide +kernel
theorem check17_3 : fixedDecision 17 3 = true := by decide +kernel
theorem check17_4 : fixedDecision 17 4 = true := by decide +kernel
theorem check17_5 : fixedDecision 17 5 = true := by decide +kernel
theorem check17_6 : fixedDecision 17 6 = true := by decide +kernel
theorem check17_7 : fixedDecision 17 7 = true := by decide +kernel
theorem check17_8 : fixedDecision 17 8 = true := by decide +kernel
theorem check17_9 : fixedDecision 17 9 = true := by decide +kernel
theorem check17_10 : fixedDecision 17 10 = true := by decide +kernel
theorem check17_11 : fixedDecision 17 11 = true := by decide +kernel
theorem check17_12 : fixedDecision 17 12 = true := by decide +kernel
theorem check17_13 : fixedDecision 17 13 = true := by decide +kernel
theorem check17_14 : fixedDecision 17 14 = true := by decide +kernel
theorem check17_15 : fixedDecision 17 15 = true := by decide +kernel
theorem check17_16 : fixedDecision 17 16 = true := by decide +kernel
theorem check17_17 : fixedDecision 17 17 = true := by decide +kernel
theorem check17_18 : fixedDecision 17 18 = true := by decide +kernel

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

/-
# The four unitary perfect numbers through dyadic exponent fifteen

The classification through thirteen is imported from the existing CurioSAI Lab
certificate. The additional exponent fourteen and fifteen proofs were assembled
by Codex gpt-6.2-sol. The generator for the two harder fourteen rows uses the
forced denominator and successor primes. Long intervals are replayed in
separate kernel-checked ranges.
-/
namespace OMA.ComponentSearch

private theorem check14_other (k : ℕ) (hk : k ≤ 15) (h11 : k ≠ 11) (h12 : k ≠ 12) :
    fixedDecision 14 k = true := by
  interval_cases k <;> first
  | contradiction
  | exact check14_0
  | exact check14_1
  | exact check14_2
  | exact check14_3
  | exact check14_4
  | exact check14_5
  | exact check14_6
  | exact check14_7
  | exact check14_8
  | exact check14_9
  | exact check14_10
  | exact check14_13
  | exact check14_14
  | exact check14_15

theorem exclude_14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2 = 14) : False := by
  obtain ⟨k, hk, xs, h, hne⟩ := fixed_a_witness hn ha
  have hprime : primeList (2^14+1).primeFactorsList := fun _ hm => Nat.prime_of_mem_primeFactorsList hm
  by_cases h11 : k = 11
  · subst k
    have hbad : (fixedPage 14 11).check 100000 = false := budgetFixedSearch_sound h hprime hne
    have hs : fixedPage 14 11 = ⟨11, ⟨2, 32768, 16385, [2]⟩, [5, 29, 113]⟩ := by decide +kernel
    rw [hs] at hbad
    exact Bool.noConfusion (page_14_11.symm.trans hbad)
  by_cases h12 : k = 12
  · subst k
    have hbad : (fixedPage 14 12).check 100000 = false := budgetFixedSearch_sound h hprime hne
    have hs : fixedPage 14 12 = ⟨12, ⟨2, 32768, 16385, [2]⟩, [5, 29, 113]⟩ := by decide +kernel
    rw [hs] at hbad
    exact Bool.noConfusion (page_14_12.symm.trans hbad)
  have hbad : fixedDecision 14 k = false := oddSearch_sound h hprime hne
  exact Bool.noConfusion ((check14_other k hk h11 h12).symm.trans hbad)

theorem classify_fifteen (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2 ≤ 15) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  by_cases h : n.factorization 2 ≤ 13
  · exact classify_thirteen n hn h
  by_cases h14 : n.factorization 2 = 14
  · exact (exclude_14 hn h14).elim
  exact (exclude_15 hn (by omega)).elim

end OMA.ComponentSearch

#print axioms OMA.ComponentSearch.classify_fifteen
