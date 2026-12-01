import OMAStatements.S_mo_428578

/-!
Partition the atoms by the support of their vectors of defining inequalities.
An atom with sufficiently small total weight could be subtracted from the
chosen representative of its support and would split that representative.
There are finitely many supports, so every atom has a uniform positive weight.
-/

open OMA.S_mo_428578

namespace MO428578

private def row {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) (i : Fin m) : ℝ :=
  ∑ j, a i j * (z j : ℝ)

private def mass {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i, row a z i

private lemma row_sub {m n : ℕ} (a : Fin m → Fin n → ℝ) (x y : Fin n → ℤ) (i : Fin m) :
    row a (x - y) i = row a x i - row a y i := by
  simp [row, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma mass_add {m n : ℕ} (a : Fin m → Fin n → ℝ) (x y : Fin n → ℤ) :
    mass a (x + y) = mass a x + mass a y := by
  simp [mass, row, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma row_le_mass {m n : ℕ} {a : Fin m → Fin n → ℝ} {x : Fin n → ℤ}
    (hx : x ∈ H a) (i : Fin m) : row a x i ≤ mass a x :=
  Finset.single_le_sum (f := row a x) (fun j _ => hx j) (Finset.mem_univ i)

private lemma exists_common_lower {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ δ > 0, ∀ i, δ ≤ f i := by
  classical
  let s := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.inf' hs id, ?_, ?_⟩
  · apply (Finset.lt_inf'_iff _).2
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · norm_num
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact hf i
  · intro i
    exact Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))

private noncomputable def support {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => 0 < row a z i)

private lemma mem_support {m n : ℕ} {a : Fin m → Fin n → ℝ} {z : Fin n → ℤ} {i : Fin m} :
    i ∈ support a z ↔ 0 < row a z i := by
  classical
  simp [support]

private lemma support_nonempty {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {ell : Fin n → ℝ} (hell : ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ell j * (z j : ℝ))
    {x : Fin n → ℤ} (hx : x ∈ H a) (hx0 : x ≠ 0) : (support a x).Nonempty := by
  by_contra hn
  have hr (i : Fin m) : row a x i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hn ⟨i, mem_support.mpr h⟩)) (hx i)
  have hneg : -x ∈ H a := by
    intro i
    change 0 ≤ row a (-x) i
    have he : row a (-x) i = -row a x i := by
      simp [row, Pi.neg_apply, Finset.sum_neg_distrib]
    simp [he, hr i]
  have h1 := hell x hx hx0
  have h2 := hell (-x) hneg (neg_ne_zero.mpr hx0)
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h2
  linarith

private lemma lower_for_support {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {ell : Fin n → ℝ} (hell : ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ell j * (z j : ℝ))
    (s : Finset (Fin m)) : ∃ c > (0 : ℝ),
      ∀ x : Fin n → ℤ, IsAtom a x → support a x = s → c ≤ mass a x := by
  classical
  by_cases hs : ∃ x, IsAtom a x ∧ support a x = s
  · obtain ⟨rep, hrep, hrepS⟩ := hs
    obtain ⟨δ, hδ, hlow⟩ := exists_common_lower
      (fun i : Fin m => if i ∈ s then row a rep i else 1) (by
        intro i
        split_ifs with hi
        · exact mem_support.mp (hrepS.symm ▸ hi)
        · norm_num)
    refine ⟨δ, hδ, fun x hx hxS => le_of_not_gt ?_⟩
    intro hsmall
    have hsNonempty : s.Nonempty := hrepS ▸ support_nonempty hell hrep.1 hrep.2.1
    obtain ⟨j, hj⟩ := hsNonempty
    have hrepLarge : δ ≤ mass a rep :=
      (by simpa [hj] using hlow j : δ ≤ row a rep j).trans (row_le_mass hrep.1 j)
    have hdiff : rep - x ∈ H a := by
      intro i
      change 0 ≤ row a (rep - x) i
      rw [row_sub, sub_nonneg]
      by_cases hi : i ∈ s
      · exact (row_le_mass hx.1 i).trans ((le_of_lt hsmall).trans (by simpa [hi] using hlow i))
      · have hz : row a x i ≤ 0 := le_of_not_gt fun h => hi (hxS ▸ mem_support.mpr h)
        exact hz.trans (hrep.1 i)
    rcases hrep.2.2 x hx.1 (rep - x) hdiff (by abel) with hzero | hzero
    · exact hx.2.1 hzero
    · have heq : rep = x := sub_eq_zero.mp hzero
      rw [heq] at hrepLarge
      linarith
  · exact ⟨1, by norm_num, fun x hx he => (hs ⟨x, hx, he⟩).elim⟩

private lemma mass_sum_ge {m n : ℕ} {a : Fin m → Fin n → ℝ} {δ : ℝ}
    (l : List (Fin n → ℤ)) (hl : ∀ x ∈ l, δ ≤ mass a x) :
    (l.length : ℝ) * δ ≤ mass a l.sum := by
  induction l with
  | nil => simp [mass, row]
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self)
    have hsum := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, List.sum_cons, mass_add]
    linarith

end MO428578

open MO428578

theorem OMA.solution : type_of% @OMA.S_mo_428578.main := by
  classical
  intro m n a _ ⟨ell, hell⟩ hatomic
  choose c hc hsupport using fun s => lower_for_support (a := a) hell s
  obtain ⟨δ, hδ, hδc⟩ := exists_common_lower c hc
  refine ⟨hatomic, fun z _ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (mass a z / δ)
  refine ⟨N, fun l hAtom hSum => ?_⟩
  have hsmall := mass_sum_ge l (fun x hx => (hδc (support a x)).trans (hsupport _ x (hAtom x hx) rfl))
  rw [hSum] at hsmall
  have hlength : (l.length : ℝ) ≤ (N : ℝ) :=
    ((le_div_iff₀ hδ).2 hsmall).trans (le_of_lt hN)
  exact_mod_cast hlength
