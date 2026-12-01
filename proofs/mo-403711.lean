import OMAStatements.S_mo_403711

/-!
The binary recurrence is represented by iterates of a polynomial differential
operator. Two steps of a weighted walk on the nonnegative integers give the
tridiagonal operator for the specialized triangular array.
-/

namespace Mo403711

open Polynomial OMA.S_mo_403711
open scoped BigOperators

private abbrev Poly := Polynomial ℝ

private noncomputable def scale (p : ℝ) : Poly := 1 + C p * X

private noncomputable def diff (p : ℝ) : Module.End ℝ Poly where
  toFun f := f + scale p * f.derivative
  map_add' f g := by simp only [derivative_add, mul_add]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_mul, derivative_C, zero_mul,
      zero_add]
    ring

private theorem diff_apply (p : ℝ) (f : Poly) :
    diff p f = f + scale p * f.derivative := rfl

private theorem diff_scale (p : ℝ) (f : Poly) :
    diff p (scale p * f) = scale p * diff p f + C p * (scale p * f) := by
  simp only [diff_apply, scale, derivative_mul, derivative_add, derivative_one,
    derivative_C, derivative_X, zero_add, zero_mul, mul_one]
  ring

private theorem diff_X_mul (p : ℝ) (f : Poly) :
    diff p (X * f) = X * diff p f + scale p * f := by
  simp only [diff_apply, derivative_mul, derivative_X, one_mul]
  ring

private noncomputable def block (p q : ℝ) (k : ℕ) (f : Poly) : Poly :=
  scale p * ((diff p)^k) f + q • (X * ((diff p)^(k+1)) f)

private theorem diff_block (p q : ℝ) (k : ℕ) (f : Poly) :
    diff p (block p q k f) =
      p • block p q k f + q • ((diff p)^(k+1)) f + block p q (k+1) f := by
  unfold block
  rw [map_add, map_smul, diff_scale, diff_X_mul]
  have h₁ : diff p (((diff p)^k) f) = ((diff p)^(k+1)) f := by
    rw [pow_succ', Module.End.mul_apply]
  have h₂ : diff p (((diff p)^(k+1)) f) = ((diff p)^(k+1+1)) f := by
    conv_rhs => rw [pow_succ', Module.End.mul_apply]
  rw [h₁, h₂]
  simp only [smul_eq_C_mul, scale]
  ring

private noncomputable def moment (p : ℝ) (i : ℕ) (f : Poly) : ℝ :=
  (((diff p)^i) f).eval 0

private theorem moment_succ (p : ℝ) (i : ℕ) (f : Poly) :
    moment p (i+1) f = moment p i (diff p f) := by
  simp [moment, pow_succ, Module.End.mul_apply]

private theorem moment_add (p : ℝ) (i : ℕ) (f g : Poly) :
    moment p i (f + g) = moment p i f + moment p i g := by
  simp [moment]

private theorem moment_smul (p : ℝ) (i : ℕ) (c : ℝ) (f : Poly) :
    moment p i (c • f) = c * moment p i f := by
  simp only [moment, map_smul, eval_smul, smul_eq_mul]

private theorem moment_block_zero (p q : ℝ) (k : ℕ) (f : Poly) :
    moment p 0 (block p q k f) = moment p k f := by
  simp [moment, block, scale, smul_eq_C_mul]

private theorem moment_power (p : ℝ) (i k : ℕ) (f : Poly) :
    moment p i (((diff p)^k) f) = moment p (i+k) f := by
  rw [moment, moment, pow_add, Module.End.mul_apply]

private noncomputable def evolve (p q : ℝ) : Module.End ℝ Poly where
  toFun := block p q 1
  map_add' f g := by
    simp only [block, map_add, mul_add, smul_add]
    abel
  map_smul' c f := by
    simp only [block, RingHom.id_apply, map_smul]
    simp only [smul_eq_C_mul]
    ring

private theorem evolve_def (p q : ℝ) (f : Poly) :
    evolve p q f = scale p * diff p f + C q * X * diff p (diff p f) := by
  change block p q 1 f = _
  simp [block, pow_succ, Module.End.mul_apply, smul_eq_C_mul, mul_assoc]

private def alt : ℕ → ℕ
  | 0 => 0
  | n+1 => 4 * alt n + 1

private theorem alt_formula (n : ℕ) : alt n = (4^n-1)/3 := by
  have e : 3 * alt n + 1 = 4 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [alt, pow_succ, ← ih]
      ring
  omega

private theorem recurrence_moment (a : ℕ → ℝ → ℝ → ℝ)
    (h0 : ∀ p q, a 0 p q = 1)
    (hodd : ∀ n p q, a (2*n+1) p q = a n p q)
    (heven : ∀ i b p q, a (2^(i+1)*(2*b+1)) p q =
      p*a (2^i*(2*b+1)) p q + q*a (2^(i+1)*b) p q + a (2^i*(4*b+1)) p q)
    (p q : ℝ) (n i : ℕ) :
    a (2^i * alt n) p q = moment p i (((evolve p q)^n) 1) := by
  induction n generalizing i with
  | zero =>
    simp only [alt, mul_zero, h0, pow_zero, Module.End.one_apply]
    induction i with
    | zero => simp [moment]
    | succ i ih => simpa [moment_succ, diff_apply] using ih
  | succ n ih =>
    let f : Poly := ((evolve p q)^n) 1
    have core (i k : ℕ) :
        a (2^i * (2^(k+1) * alt n + 1)) p q = moment p i (block p q k f) := by
      induction i generalizing k with
      | zero =>
        rw [moment_block_zero]
        rw [show 2^0 * (2^(k+1) * alt n + 1) = 2*(2^k * alt n)+1 by
          simp only [pow_zero, one_mul, pow_succ]; ring, hodd]
        exact ih k
      | succ i hi =>
        rw [moment_succ, diff_block, moment_add, moment_add, moment_smul, moment_smul,
          moment_power, ← hi k, ← hi (k+1), ← ih (i + (k+1))]
        have b₁ : 2^(k+1) * alt n + 1 = 2*(2^k * alt n)+1 := by rw [pow_succ]; ring
        have b₂ : 2^(k+1+1) * alt n + 1 = 4*(2^k * alt n)+1 := by
          rw [pow_succ, pow_succ]; ring
        have b₃ : 2^(i+(k+1)) * alt n = 2^(i+1) * (2^k * alt n) := by
          rw [show i+(k+1) = i+1+k by omega, pow_add]
          ring
        rw [b₂, b₃, b₁]
        exact heven i (2^k * alt n) p q
    have hn : ((evolve p q)^(n+1)) (1 : Poly) = block p q 1 f := by
      rw [pow_succ', Module.End.mul_apply]
      rfl
    rw [hn, alt]
    exact core i 1

private def up (p q : ℝ) (h : ℕ) : ℝ :=
  (1 + p * h) * (p + q + p*q*h)

private def level (p q : ℝ) (h : ℕ) : ℝ :=
  1 + (2*p+2*q-p*q)*h + 2*p*q*(h:ℝ)^2

private def down (q : ℝ) (h : ℕ) : ℝ :=
  h * (1 + q * ((h:ℝ)-1))

private theorem evolve_zero (p q : ℝ) :
    evolve p q (1 : Poly) = up p q 0 • X + level p q 0 • 1 := by
  simp [evolve_def, diff_apply, scale, up, level, smul_eq_C_mul, C_add]
  ring

private theorem diff_twice (p : ℝ) (f : Poly) :
    diff p (diff p f) = f + C (p+2) * scale p * f.derivative +
      scale p ^ 2 * f.derivative.derivative := by
  simp only [diff_apply, derivative_add, derivative_mul, scale, derivative_one, derivative_C,
    derivative_X, zero_add, zero_mul, mul_one, C_add, C_ofNat]
  ring

private theorem evolve_monomial (p q : ℝ) (h : ℕ) :
    evolve p q (X ^ (h+1)) =
      up p q (h+1) • X^(h+2) + level p q (h+1) • X^(h+1) + down q (h+1) • X^h := by
  cases h with
  | zero =>
    simp [evolve_def, diff_apply, scale, up, level, down, derivative_mul,
      derivative_add, smul_eq_C_mul, C_add, C_mul, C_sub, C_ofNat]
    ring
  | succ j =>
    rw [evolve_def, diff_twice]
    simp only [diff_apply, derivative_X_pow_succ, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [up, level, down, smul_eq_C_mul, scale, Nat.cast_add, Nat.cast_one, C_add, C_mul,
      C_sub, map_one, C_ofNat, map_pow]
    simp only [pow_succ (X : Poly) (j+1+1), pow_succ (X : Poly) (j+1), pow_succ (X : Poly) j]
    ring

private def rise (p q : ℝ) (h : ℕ) : ℝ :=
  (h+1 : ℝ) * (1+p*h) * (1+q*h) * (p+q+p*q*h)

private theorem rise_eq (p q : ℝ) (h : ℕ) :
    up p q h * down q (h+1) = rise p q h := by
  simp [up, down, rise, Nat.cast_add]
  ring

private def walk (r b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, h => if h = 0 then 1 else 0
  | n+1, 0 => r 0 * walk r b n 1 + b 0 * walk r b n 0
  | n+1, h+1 => r (h+1) * walk r b n (h+2) + b (h+1) * walk r b n (h+1) + walk r b n h

private def downProduct (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => down q (h+1) * downProduct q h

private theorem monomial_walk (p q : ℝ) (n h : ℕ) :
    (((evolve p q)^n) (X^h)).eval 0 =
      downProduct q h * walk (rise p q) (level p q) n h := by
  induction n generalizing h with
  | zero =>
    by_cases hh : h = 0 <;> simp [walk, hh, downProduct]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases h with
    | zero =>
      simp only [pow_zero, evolve_zero, map_add, map_smul, eval_add, eval_smul, smul_eq_mul,
        downProduct, walk, one_mul]
      rw [← pow_one (X : Poly), ih (1 : ℕ)]
      have hz := ih 0
      simp only [pow_zero, downProduct, one_mul] at hz
      rw [hz, ← rise_eq]
      simp only [downProduct, mul_one]
      ring
    | succ h =>
      rw [evolve_monomial]
      simp only [map_add, map_smul, eval_add, eval_smul, smul_eq_mul]
      rw [ih (h+2), ih (h+1), ih h, walk]
      rw [show downProduct q (h+2) = down q (h+2) * downProduct q (h+1) by rfl,
        ← rise_eq]
      rw [show downProduct q (h+1) = down q (h+1) * downProduct q h by rfl]
      ring

private theorem eval_evolve (p q : ℝ) (n : ℕ) :
    (((evolve p q)^n) (1 : Poly)).eval 0 = walk (rise p q) (level p q) n 0 := by
  simpa [downProduct] using monomial_walk p q n 0

private theorem eval_evolve_symm (p q : ℝ) (n : ℕ) :
    (((evolve p q)^n) (1 : Poly)).eval 0 = (((evolve q p)^n) (1 : Poly)).eval 0 := by
  have hr : rise p q = rise q p := by funext h; unfold rise; ring
  have hl : level p q = level q p := by funext h; unfold level; ring
  rw [eval_evolve, eval_evolve, hr, hl]

private noncomputable def alpha (q : ℝ) (h : ℕ) : ℝ :=
  (h+1 : ℝ) * (1+q*h/2)

private noncomputable def dyck (q : ℝ) : ℕ → ℕ → ℝ
  | 0, h => if h = 0 then 1 else 0
  | t+1, 0 => alpha q 0 * dyck q t 1
  | t+1, h+1 => alpha q (h+1) * dyck q t (h+2) + dyck q t h

private theorem dyck_short (q : ℝ) (t h : ℕ) (hh : t < h) : dyck q t h = 0 := by
  induction t generalizing h with
  | zero =>
    simp [dyck, Nat.ne_of_gt hh]
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [dyck, ih (h+2) (by omega), ih h (by omega), mul_zero, zero_add]

private theorem dyck_diagonal (q : ℝ) (h : ℕ) : dyck q h h = 1 := by
  induction h with
  | zero => simp [dyck]
  | succ h ih =>
    rw [dyck, dyck_short q h (h+2) (by omega), mul_zero, zero_add, ih]

private theorem dyck_contract (q : ℝ) (n h : ℕ) :
    dyck q (2*n) (2*h) = walk (rise 2 q) (level 2 q) n h := by
  induction n generalizing h with
  | zero =>
    simp [dyck, walk]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    cases h with
    | zero =>
      change alpha q 0 * (alpha q 1 * dyck q (2*n) 2 + dyck q (2*n) 0) = _
      have h₀ := ih 0
      have h₁ := ih 1
      norm_num at h₀ h₁
      rw [h₀, h₁, walk]
      have up₀ : alpha q 0 = 1 := by norm_num [alpha]
      have up₁ : alpha q 1 = q + 2 := by norm_num [alpha] <;> ring
      have rise₀ : rise 2 q 0 = q + 2 := by norm_num [rise] <;> ring
      have level₀ : level 2 q 0 = 1 := by norm_num [level]
      rw [up₀, up₁, rise₀, level₀]
      ring
    | succ h =>
      rw [show 2 * h.succ = 2*h+2 by omega]
      change
        alpha q (2*h+2) * (alpha q (2*h+3) * dyck q (2*n) (2*h+4) +
          dyck q (2*n) (2*h+2)) +
        (alpha q (2*h+1) * dyck q (2*n) (2*h+2) + dyck q (2*n) (2*h)) = _
      rw [show 2*h+4 = 2*(h+2) by omega, show 2*h+2 = 2*(h+1) by omega,
        ih (h+2), ih (h+1), ih h, walk]
      simp only [alpha, rise, level, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem weight_eval (q : ℝ) (h : ℕ) : (weight h).eval (q-1) = alpha q h := by
  simp [weight, alpha]
  ring

private theorem row_dyck (q : ℝ) (n h : ℕ) :
    (row n h).eval (q-1) = dyck q (2*n+h) h := by
  induction n generalizing h with
  | zero =>
    simp [row, dyck_diagonal]
  | succ n ihn =>
    induction h with
    | zero =>
      rw [row]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, eval_mul, weight_eval, ihn]
      rw [show 2*(n+1)+0 = (2*n+1)+1 by omega, dyck]
    | succ h ihh =>
      have step : row (n+1) (h+1) = row (n+1) h + weight (h+1) * row n (h+2) := by
        conv_lhs => rw [row, Finset.sum_range_succ]
        rfl
      rw [step, eval_add, eval_mul, ihh, weight_eval, ihn]
      rw [show 2*(n+1) + h.succ = (2*n+(h+2))+1 by omega, dyck]
      rw [show 2*n+(h+2) = 2*(n+1)+h by omega]
      ac_rfl

private theorem row_degree (n h : ℕ) : (row n h).natDegree ≤ n := by
  induction n generalizing h with
  | zero => simp [row]
  | succ n ih =>
    rw [row]
    apply natDegree_sum_le_of_forall_le
    intro j _
    have hw : (weight j).natDegree ≤ 1 := by
      unfold weight
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans (by simp)
      · simp
    exact natDegree_mul_le.trans (by have := ih (j+1); omega)

private theorem row_eval (n : ℕ) (q : ℝ) :
    (row n 0).eval (q-1) =
      ∑ k ∈ Finset.range (n+1), (q-1)^(n-k) * T n k := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (row_degree n 0))]
  rw [← Finset.sum_range_reflect (fun j => (row n 0).coeff j * (q-1)^j) (n+1)]
  apply Finset.sum_congr rfl
  intro j _
  simp [T, mul_comm]

theorem result : type_of% @OMA.S_mo_403711.main := by
  intro a h0 hodd heven n q
  dsimp only
  rw [← alt_formula]
  have hm (p q : ℝ) : a (alt n) p q = (((evolve p q)^n) (1 : Poly)).eval 0 := by
    simpa [moment] using recurrence_moment a h0 hodd heven p q n 0
  constructor
  · rw [hm, hm, eval_evolve_symm]
  · rw [← row_eval, hm, eval_evolve_symm q 2 n, eval_evolve, row_dyck]
    simpa using (dyck_contract q n 0).symm

end Mo403711

theorem OMA.solution : type_of% @OMA.S_mo_403711.main := Mo403711.result
