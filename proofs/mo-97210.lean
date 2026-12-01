import OMAStatements.S_mo_97210

/-!
A positive grading would give polynomial decompositions of X(X−1) and X²(X−1).
Their quotient is integral. It would simultaneously induce a contraction of the
two roots of X(X−1) and fix both roots.
-/

namespace Mo97210

open Polynomial OMA.S_mo_97210

universe u

private abbrev Outer (k : Type u) [Semiring k] := Polynomial (Polynomial k)

private theorem quotient_polynomial {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] {g h : A} (hg : g ≠ 0) (relation : h^2 = h*g+g^3) :
    ∃ z : A, h = z*g ∧ z^2-z = g := by
  let ι := algebraMap A (FractionRing A)
  have injective : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  have hg' : ι g ≠ 0 := by
    intro hg0
    apply hg
    apply injective
    rw [show ι (0 : A) = 0 from map_zero _]
    exact hg0
  have relation' : (ι h)^2 = ι h * ι g + (ι g)^3 := by
    simpa only [map_pow, map_add, map_mul] using congrArg ι relation
  let x := ι h / ι g
  have quadratic : x^2-x = ι g := by
    dsimp [x]
    field_simp [hg']
    linear_combination relation'
  have integral : IsIntegral A x := by
    refine ⟨X^2-(X+C g), monic_X_pow_sub ?_, ?_⟩
    · apply (degree_add_le _ _).trans_lt
      exact max_lt_iff.mpr ⟨by simp, degree_C_le.trans_lt (by norm_num)⟩
    · change aeval x (X^2-(X+C g)) = 0
      simp only [map_sub, map_pow, map_add, aeval_X, aeval_C]
      rw [← sub_sub, quadratic, sub_self]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
  refine ⟨z, injective ?_, injective ?_⟩
  · rw [map_mul, show ι z = x from hz]
    exact (div_mul_cancel₀ _ hg').symm
  · simpa only [map_sub, map_pow, show ι z = x from hz] using quadratic

private theorem eq_zero_or_one {A : Type*} [CommRing A] [IsDomain A] {z : A}
    (h : z^2-z=0) : z = 0 ∨ z = 1 := by
  have eq : z*(z-1)=0 := by linear_combination h
  rcases mul_eq_zero.mp eq with hz | hz
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp hz)

private theorem nonzero_loop (k : Type u) [Field k] :
    ((X : k[X])^2-X) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : k[X] => p.coeff 2) h
  simp [coeff_sub, coeff_X_pow, coeff_X] at hc

private theorem loop_vanishes {k : Type u} [Field k] {p : k[X]}
    (hp : p ∈ loopSet (⊤ : NonUnitalSubring k)) {c : k} (hc : c = 0 ∨ c = 1) :
    p.eval c = 0 := by
  obtain ⟨f, _, rfl⟩ := hp
  rcases hc with rfl | rfl <;> simp

set_option maxHeartbeats 600000 in
private theorem result_aux (k : Type u) [Field k]
    (grading : ℕ → AddSubgroup k[X]) (zero_degree : grading 0 = ⊥)
    (contained : ∀ i p, p ∈ grading i → p ∈ loopSet (⊤ : NonUnitalSubring k))
    (decompose : ∀ p ∈ loopSet (⊤ : NonUnitalSubring k),
      ∃! h : Outer k, h.eval 1 = p ∧ ∀ i, h.coeff i ∈ grading i)
    (closure_mul : ∀ i j p q, p ∈ grading i → q ∈ grading j → p*q ∈ grading (i+j)) :
    False := by
  let g : k[X] := X^2-X
  let h : k[X] := X*g
  have hg : g ≠ 0 := nonzero_loop k
  have hg_mem : g ∈ loopSet (⊤ : NonUnitalSubring k) :=
    ⟨1, fun _ => trivial, by simp [g]⟩
  have hh_mem : h ∈ loopSet (⊤ : NonUnitalSubring k) :=
    ⟨X, fun _ => trivial, by dsimp [h, g]; ring⟩
  have hh2_mem : h^2 ∈ loopSet (⊤ : NonUnitalSubring k) :=
    ⟨X^2*g, fun _ => trivial, by dsimp [h, g]; ring⟩
  obtain ⟨G, ⟨G_eval, G_grade⟩, _⟩ := decompose g hg_mem
  obtain ⟨H, ⟨H_eval, H_grade⟩, _⟩ := decompose h hh_mem
  have grade_add {S T : Outer k} (s : ∀ i, S.coeff i ∈ grading i)
      (t : ∀ i, T.coeff i ∈ grading i) (i : ℕ) : (S+T).coeff i ∈ grading i := by
    rw [coeff_add]
    exact (grading i).add_mem (s i) (t i)
  have grade_mul {S T : Outer k} (s : ∀ i, S.coeff i ∈ grading i)
      (t : ∀ i, T.coeff i ∈ grading i) (i : ℕ) : (S*T).coeff i ∈ grading i := by
    rw [coeff_mul]
    apply AddSubgroup.sum_mem
    intro ab hab
    obtain ⟨a,b⟩ := ab
    have hab' : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    simpa only [hab'] using closure_mul a b (S.coeff a) (T.coeff b) (s a) (t b)
  have h_rel : h^2=h*g+g^3 := by dsimp [h, g]; ring
  obtain ⟨J, _, unique⟩ := decompose (h^2) hh2_mem
  have G_cube_grade (i : ℕ) : (G^3).coeff i ∈ grading i := by
    rw [show G^3=(G*G)*G by ring]
    exact grade_mul (S := G*G) (T := G) (grade_mul G_grade G_grade) G_grade i
  have rel : H^2=H*G+G^3 := by
    have left : H^2=J := unique _ ⟨by rw [eval_pow, H_eval], by
      simpa only [pow_two] using grade_mul H_grade H_grade⟩
    have right : H*G+G^3=J := unique _ ⟨by
      simp only [eval_add, eval_mul, eval_pow, G_eval, H_eval, h_rel], by
      exact grade_add (S := H*G) (T := G^3) (grade_mul H_grade G_grade) G_cube_grade⟩
    exact left.trans right.symm
  have G_ne : G ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at G_eval
    exact hg G_eval.symm
  obtain ⟨Z, HZ, Z_rel⟩ := quotient_polynomial G_ne rel
  have Z_eval_one : Z.eval 1 = X := by
    have e : Z.eval 1 * g = X*g := by
      have hh := congrArg (fun S : Outer k => S.eval 1) HZ
      simpa only [eval_mul, G_eval, H_eval, h] using hh.symm
    exact mul_right_cancel₀ hg e
  have G_at_zero : G.eval 0 = 0 := by
    have hc := G_grade 0
    rw [zero_degree, AddSubgroup.mem_bot] at hc
    exact (coeff_zero_eq_eval_zero G).symm.trans hc
  have Z_at_zero : Z.eval 0 = 0 ∨ Z.eval 0 = 1 := by
    apply eq_zero_or_one
    have e := congrArg (fun S : Outer k => S.eval 0) Z_rel
    simpa only [eval_sub, eval_pow, G_at_zero] using e
  have inner (c : k) (hc : c = 0 ∨ c = 1) :
      Z.map (evalRingHom c) = C c := by
    have hG : G.map (evalRingHom c) = 0 := by
      ext i
      simpa only [coeff_map, coe_evalRingHom, coeff_zero] using
        loop_vanishes (contained i (G.coeff i) (G_grade i)) hc
    have eq : (Z.map (evalRingHom c))^2-Z.map (evalRingHom c) = 0 := by
      have e := congrArg (mapRingHom (evalRingHom c)) Z_rel
      simpa only [map_pow, map_sub, coe_mapRingHom, hG] using e
    have ev : (Z.map (evalRingHom c)).eval 1 = c := by
      have e := eval_map_apply (p := Z) (evalRingHom c) (1 : k[X])
      simpa [Z_eval_one] using e
    rcases eq_zero_or_one eq with hz | hz
    · rw [hz, eval_zero] at ev
      rw [hz, ← ev, map_zero]
    · rw [hz, eval_one] at ev
      rw [hz, ← ev, map_one]
  have two_ends (c : k) (hc : c = 0 ∨ c = 1) : (Z.eval 0).eval c = c := by
    have ev := eval_map_apply (p := Z) (evalRingHom c) (0 : k[X])
    simpa [inner c hc] using ev.symm
  rcases Z_at_zero with hz | hz
  · have e := two_ends 1 (Or.inr rfl)
    rw [hz, eval_zero] at e
    exact zero_ne_one e
  · have e := two_ends 0 (Or.inl rfl)
    rw [hz, eval_one] at e
    exact one_ne_zero e

theorem result : type_of% @OMA.S_mo_97210.main := by
  intro h
  obtain ⟨G, h0, h1, h2, h3⟩ := h (ULift ℚ) ⊤
  exact result_aux (ULift ℚ) G h0 h1 h2 h3

end Mo97210

theorem OMA.solution : type_of% @OMA.S_mo_97210.main := Mo97210.result
