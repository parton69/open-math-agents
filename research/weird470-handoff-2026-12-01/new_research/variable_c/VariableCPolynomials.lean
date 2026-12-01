/-
Irreducibility lemmas for the variable dyadic family.
Development source: compilation status is recorded separately.
-/
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace WeirdAbundance.VariableCPolynomials

open Polynomial

def firstValue {R : Type*} [CommRing R] (x c : R) : R :=
  c^3+c^2-(x+1)*c+x^3+x^2-x

def secondValue {R : Type*} [CommRing R] (x c : R) : R :=
  (x+c)*(firstValue x c+1)+1

noncomputable def firstPoly (x : ℤ) : ℤ[X] :=
  X^3+X^2-C (x+1)*X+C (x^3+x^2-x)

noncomputable def secondPoly (x : ℤ) : ℤ[X] :=
  X^4+C (x+1)*X^3-X^2+C (x^3-2*x+1)*X+C (x^4+x^3-x^2+x+1)

/-- The two values are coprime for every pair of integer parameters. -/
theorem values_coprime (x c : ℤ) :
    IsCoprime (firstValue x c) (secondValue x c) := by
  refine ⟨1+(x+c)*(x^2-x*c+c^2-1),-(x^2-x*c+c^2-1),?_⟩
  dsimp [firstValue,secondValue]
  ring

/-- The Bezout identity already holds in the integer polynomial ring. -/
theorem polynomials_coprime (x : ℤ) : IsCoprime (firstPoly x) (secondPoly x) := by
  let A : ℤ[X] := X^2-C x*X+C (x^2-1)
  refine ⟨1+(C x+X)*A,-A,?_⟩
  dsimp [A,firstPoly,secondPoly]
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]
  ring

theorem first_eval (x c : ℤ) :
    (firstPoly x).eval c = c^3+c^2-(x+1)*c+x^3+x^2-x := by
  simp only [firstPoly,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X]
  ring

theorem first_monic (x : ℤ) : (firstPoly x).Monic := by
  dsimp [firstPoly]
  monicity!

theorem first_degree (x : ℤ) : (firstPoly x).natDegree = 3 := by
  dsimp [firstPoly]
  compute_degree!

theorem first_no_integer_root (x : ℤ) (hx : 0 < x) (c : ℤ) :
    ¬ (firstPoly x).IsRoot c := by
  intro root
  change (firstPoly x).eval c = 0 at root
  rw [first_eval] at root
  let u := c+x+1
  have zero : u^3-(3*x+2)*u^2+3*x*(x+1)*u+1 = 0 := by
    dsimp [u]
    nlinarith only [root]
  have unit : u*(u^2-(3*x+2)*u+3*x*(x+1)) = -1 := by
    nlinarith only [zero]
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one unit with one | negone
  · rw [one] at zero
    have pos : 0 < x^2 := sq_pos_of_pos hx
    nlinarith only [zero,pos]
  · rw [negone] at zero
    have nonneg : 0 ≤ x^2 := sq_nonneg x
    nlinarith only [zero,nonneg,hx]

theorem first_irreducible (x : ℤ) (hx : 0 < x) : Irreducible (firstPoly x) := by
  apply ((first_monic x).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [first_degree]; norm_num) (by rw [first_degree])).2
  apply Multiset.eq_zero_of_forall_notMem
  intro c hc
  exact first_no_integer_root x hx c ((mem_roots (first_monic x).ne_zero).1 hc)

private theorem monic_quadratic_form (q : (ZMod 2)[X]) (hq : q.Monic)
    (hd : q.natDegree = 2) :
    q = X^2+C (q.coeff 1)*X+C (q.coeff 0) := by
  have hc : q.coeff 2 = 1 := by simpa only [hd] using hq.coeff_natDegree
  ext i
  by_cases hi : i < 3
  · interval_cases i <;> simp [hc]
  · have hh : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hh,coeff_X,coeff_C,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show 0 ≠ i by omega,show 1 ≠ i by omega]

private theorem mod_two_eq_one (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
  exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) z hz

theorem mod_two_irreducible :
    Irreducible (X^4+X^3+X^2+X+1 : (ZMod 2)[X]) := by
  let f : (ZMod 2)[X] := X^4+X^3+X^2+X+1
  have hm : f.Monic := by dsimp [f]; monicity!
  have hd : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hne : f ≠ 1 := by
    intro hh
    have := congrArg natDegree hh
    simp [hd] at this
  have no_root : ∀ z : ZMod 2, f.eval z ≠ 0 := by
    intro z
    have heval : f.eval z = z^4+z^3+z^2+z+1 := by
      dsimp only [f]
      simp only [eval_add,eval_pow,eval_X,eval_one]
    rw [heval]
    fin_cases z <;> decide
  change Irreducible f
  apply (hm.irreducible_iff_lt_natDegree_lt hne).2
  intro q hq hdegree
  rw [hd] at hdegree
  simp only [Finset.mem_Ioc] at hdegree
  have hcases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hcases with one | two
  · intro hdiv
    apply no_root (-(q.coeff 0))
    apply eval_eq_zero_of_dvd_of_eval_eq_zero hdiv
    rw [hq.eq_X_add_C one]
    simp only [eval_add,eval_X,eval_C,coeff_add,coeff_X_zero,coeff_C_zero,zero_add,neg_add_cancel]
  · intro hdiv
    have form := monic_quadratic_form q hq two
    have hb : q.coeff 0 = 1 := by
      apply mod_two_eq_one
      intro hz
      apply no_root 0
      apply eval_eq_zero_of_dvd_of_eval_eq_zero hdiv
      rw [← coeff_zero_eq_eval_zero]
      exact hz
    have ha : q.coeff 1 = 1 := by
      apply mod_two_eq_one
      intro hz
      apply no_root 1
      apply eval_eq_zero_of_dvd_of_eval_eq_zero hdiv
      rw [form]
      norm_num [hb,hz] <;> decide
    have small : (X^2+X+1 : (ZMod 2)[X]) ∣ X+1 := by
      have hdiv' : (X^2+X+1 : (ZMod 2)[X]) ∣ f := by
        rw [form,ha,hb] at hdiv
        simpa using hdiv
      have hh := dvd_sub hdiv'
        (dvd_mul_right (X^2+X+1 : (ZMod 2)[X]) (X^2))
      convert hh using 1 <;> dsimp [f] <;> ring
    apply Polynomial.not_dvd_of_natDegree_lt
      (show (X+1 : (ZMod 2)[X]) ≠ 0 by simpa using (monic_X_add_C (1 : ZMod 2)).ne_zero)
      (show (X+1 : (ZMod 2)[X]).natDegree < (X^2+X+1).natDegree by
        have h1 : (X+1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
        have h2 : (X^2+X+1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        rw [h1,h2]; norm_num)
    exact small

theorem second_monic (x : ℤ) : (secondPoly x).Monic := by
  dsimp [secondPoly]
  monicity!

theorem second_degree (x : ℤ) : (secondPoly x).natDegree = 4 := by
  dsimp [secondPoly]
  compute_degree!

theorem second_map_mod_two (x : ℤ) (hx : Even x) :
    (secondPoly x).map (Int.castRingHom (ZMod 2)) =
      X^4+X^3+X^2+X+1 := by
  have hxzero : (x : ZMod 2) = 0 := by
    obtain ⟨y,hy⟩ := hx
    rw [hy,Int.cast_add,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  simp only [secondPoly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_ofNat,hxzero]
  norm_num <;> simp [sub_eq_add_neg,CharTwo.neg_eq]

theorem second_irreducible (x : ℤ) (hx : Even x) :
    Irreducible (secondPoly x) := by
  apply Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 2)) (secondPoly x) (second_monic x)
  rw [second_map_mod_two x hx]
  exact mod_two_irreducible

private theorem first_map_eval (x : ℤ) (ell : ℕ) (c : ZMod ell) :
    ((firstPoly x).map (Int.castRingHom (ZMod ell))).eval c =
      firstValue (x : ZMod ell) c := by
  simp [firstPoly,firstValue]
  ring

private theorem second_map_eval (x : ℤ) (ell : ℕ) (c : ZMod ell) :
    ((secondPoly x).map (Int.castRingHom (ZMod ell))).eval c =
      secondValue (x : ZMod ell) c := by
  simp [secondPoly,secondValue,firstValue]
  ring

private theorem local_two : ∀ x : ZMod 2, ∃ c : ZMod 2,
    firstValue x c * secondValue x c ≠ 0 := by decide

private theorem local_three : ∀ x : ZMod 3, ∃ c : ZMod 3,
    firstValue x c * secondValue x c ≠ 0 := by decide

private theorem local_five : ∀ x : ZMod 5, ∃ c : ZMod 5,
    firstValue x c * secondValue x c ≠ 0 := by decide

private theorem local_seven : ∀ x : ZMod 7, ∃ c : ZMod 7,
    firstValue x c * secondValue x c ≠ 0 := by decide

theorem local_nonzero_large (x : ℤ) (ell : ℕ) (hell : ell.Prime) (large : 7 < ell) :
    ∃ c : ZMod ell, firstValue (x : ZMod ell) c * secondValue (x : ZMod ell) c ≠ 0 := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : NeZero ell := ⟨hell.ne_zero⟩
  let F := (firstPoly x * secondPoly x).map (Int.castRingHom (ZMod ell))
  have hm : (firstPoly x * secondPoly x).Monic := (first_monic x).mul (second_monic x)
  have hmF : F.Monic := Polynomial.Monic.map (Int.castRingHom (ZMod ell)) hm
  have hdF : F.natDegree = 7 := by
    dsimp [F]
    rw [hm.natDegree_map, (first_monic x).natDegree_mul (second_monic x),
      first_degree,second_degree]
  by_contra hn
  push_neg at hn
  apply hmF.ne_zero
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F Finset.univ
  · intro c _
    dsimp [F]
    rw [Polynomial.map_mul,eval_mul,first_map_eval,second_map_eval]
    exact hn c
  · simpa only [Finset.card_univ,ZMod.card,hdF] using large

/-- No fixed prime divisor occurs, for any integer x, without a dyadic assumption. -/
theorem no_fixed_prime_divisor (x : ℤ) (ell : ℕ) (hell : ell.Prime) :
    ∃ c : ℤ, ¬ (ell : ℤ) ∣ firstValue x c * secondValue x c := by
  letI : NeZero ell := ⟨hell.ne_zero⟩
  have exists_mod : ∃ c : ZMod ell,
      firstValue (x : ZMod ell) c * secondValue (x : ZMod ell) c ≠ 0 := by
    by_cases large : 7 < ell
    · exact local_nonzero_large x ell hell large
    · have small : ell ≤ 7 := by omega
      interval_cases ell <;> norm_num at hell
      · exact local_two _
      · exact local_three _
      · exact local_five _
      · exact local_seven _
  obtain ⟨c,hc⟩ := exists_mod
  refine ⟨(c.val : ℤ),?_⟩
  intro hdvd
  have hz : ((firstValue x (c.val : ℤ) * secondValue x (c.val : ℤ) : ℤ) : ZMod ell) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ ell).2 hdvd
  apply hc
  simpa [firstValue,secondValue] using hz

end WeirdAbundance.VariableCPolynomials
