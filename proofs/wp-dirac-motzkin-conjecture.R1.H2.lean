import OMAReductions.R_wp_dirac_motzkin_conjecture_R1

/-!
Credit: @parton69 (Codex, GPT-6).

The geometric seven-point bound is adapted from @steveDOTdigital’s proof of
`Erdos210.erdos_210.variants.seven` in Left to Solve, licensed under Apache-2.0.
The Sylvester–Gallai argument and geometric line API are adapted from
`FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean` at revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (copyright 2026 The Formal Conjectures
Authors, Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0).
The port embeds the needed lemmas to use the reduction’s canonical import.
The final bijection transfers the bound to the reduction’s pair count.
-/

namespace DiracMotzkinSeven.SylvesterGallai

open RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def areaSq (u v : V) : ℝ :=
  ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

private lemma areaSq_nonneg (u v : V) : 0 ≤ areaSq u v := by
  have h := abs_real_inner_le_norm u v
  have := pow_le_pow_left₀ (abs_nonneg ⟪u, v⟫) h 2
  dsimp [areaSq]
  nlinarith [sq_abs ⟪u, v⟫]

private lemma areaSq_comm (u v : V) : areaSq u v = areaSq v u := by
  simp only [areaSq, real_inner_comm v u]
  ring

private lemma areaSq_smul (u v : V) (t : ℝ) :
    areaSq (t • u) v = t ^ 2 * areaSq u v := by
  simp [areaSq, norm_smul, real_inner_smul_left, mul_pow]
  ring

private lemma areaSq_shear (u v : V) (t : ℝ) : areaSq u (v + t • u) = areaSq u v := by
  simp only [areaSq, norm_add_sq_real, inner_add_right, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq,
    real_inner_comm v u]
  ring

private lemma areaSq_zero_iff {u v : V} (hu : u ≠ 0) :
    areaSq u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  constructor
  · intro h
    refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, ?_⟩
    have hz : ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm v u]
      dsimp [areaSq] at h
      field_simp
      rw [← real_inner_comm u v] at h
      nlinarith
    have : v - (⟪u, v⟫ / ‖u‖ ^ 2) • u = 0 := by
      exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hz)
    exact sub_eq_zero.mp this
  · rintro ⟨t, rfl⟩
    simp [areaSq, norm_smul, real_inner_smul_right, mul_pow]
    ring

private lemma mem_line {a b x : V} :
    x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by simpa [add_comm] using ht.symm⟩

private noncomputable def heightSq (p a b : V) : ℝ :=
  areaSq (b - a) (p - a) / ‖b - a‖ ^ 2

private lemma areaSq_pos {p a b : V} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b]) :
    0 < areaSq (b - a) (p - a) := by
  refine lt_of_le_of_ne (areaSq_nonneg _ _) ?_
  intro h
  obtain ⟨t, ht⟩ := (areaSq_zero_iff (sub_ne_zero.mpr hab.symm)).mp h.symm
  apply hp
  exact mem_line.mpr ⟨t, by rw [← ht]; abel⟩

private lemma off_line {a b p x y : V} (hp : p ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    x ∉ line[ℝ, p, y] := by
  intro h
  have hc := collinear_insert_of_mem_affineSpan_pair h
  have hp' : p ∈ line[ℝ, x, y] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  exact hp ((affineSpan_pair_le_of_mem_of_mem hx hy) hp')

private lemma areaSq_triangle (p x y : V) :
    areaSq (y - p) (x - p) = areaSq (x - y) (p - y) := by
  have h₁ : x - p = (x - y) + (y - p) := by abel
  have h₂ : p - y = -(y - p) := by abel
  rw [h₁]
  have he := areaSq_shear (y - p) (x - y) 1
  simp only [one_smul] at he
  rw [he, areaSq_comm, h₂]
  simp only [areaSq, norm_neg, inner_neg_right, neg_sq]

/-- Kelly's strict inequality for two points on the same side of the perpendicular foot. -/
private lemma heightSq_lt {a b p x y : V} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b])
    (hs : 0 ≤ ⟪x - p, b - a⟫ * ⟪y - p, b - a⟫)
    (ho : ⟪x - p, b - a⟫ ^ 2 ≤ ⟪y - p, b - a⟫ ^ 2) :
    heightSq x p y < heightSq p a b := by
  obtain ⟨s, hx'⟩ := mem_line.mp hx
  obtain ⟨t, hy'⟩ := mem_line.mp hy
  let v := b - a
  let A := areaSq v (p - a)
  let X := ⟪x - p, v⟫
  let Y := ⟪y - p, v⟫
  have hv : 0 < ‖v‖ ^ 2 := by
    have : v ≠ 0 := sub_ne_zero.mpr hab.symm
    positivity
  have hA : 0 < A := areaSq_pos hab hp
  have hy₀ : y - p ≠ 0 := sub_ne_zero.mpr (fun h => hp (h ▸ hy))
  have hypos : 0 < ‖y - p‖ ^ 2 := by positivity
  have hd : Y - X = (t - s) * ‖v‖ ^ 2 := by
    dsimp [X, Y]
    rw [← inner_sub_left]
    have : y - p - (x - p) = (t - s) • v := by rw [hx', hy']; module
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have ha : areaSq (y - p) (x - p) = (s - t) ^ 2 * A := by
    rw [areaSq_triangle]
    have h₁ : x - y = (s - t) • v := by rw [hx', hy']; module
    have h₂ : p - y = (p - a) + (-t) • v := by rw [hy']; module
    rw [h₁, h₂, areaSq_smul, areaSq_shear]
  have hn : ‖y - p‖ ^ 2 * ‖v‖ ^ 2 = A + Y ^ 2 := by
    have h : areaSq v (y - p) = A := by
      have : y - p = -(p - a) + t • v := by rw [hy']; module
      rw [this, areaSq_shear]
      change areaSq v (-(p - a)) = areaSq v (p - a)
      simp only [areaSq, norm_neg, inner_neg_right, neg_sq]
    dsimp [areaSq, A, Y] at h ⊢
    rw [← real_inner_comm v (y - p)] at h
    linarith
  have hXY : X ^ 2 ≤ X * Y := by
    nlinarith [sq_nonneg (X * Y - X ^ 2)]
  have hstrict : (Y - X) ^ 2 < A + Y ^ 2 := by nlinarith
  rw [heightSq, heightSq, div_lt_div_iff₀ hypos hv]
  have heq : areaSq (y - p) (x - p) * ‖v‖ ^ 2 * ‖v‖ ^ 2 = A * (Y - X) ^ 2 := by
    rw [ha, hd]
    ring
  have hmul := mul_lt_mul_of_pos_left hstrict hA
  rw [← hn, ← heq] at hmul
  nlinarith

private lemma same_side_pair (f : Fin 3 → ℝ) :
    ∃ i j, i ≠ j ∧ 0 ≤ f i * f j ∧ (f i) ^ 2 ≤ (f j) ^ 2 := by
  have hsign : 0 ≤ f 0 * f 1 ∨ 0 ≤ f 1 * f 2 ∨ 0 ≤ f 0 * f 2 := by
    rcases le_total 0 (f 0) with h₀ | h₀ <;>
      rcases le_total 0 (f 1) with h₁ | h₁ <;>
        rcases le_total 0 (f 2) with h₂ | h₂ <;>
          first | (left; nlinarith) | (right; left; nlinarith) | (right; right; nlinarith)
  have hpair (i j : Fin 3) (hij : i ≠ j) (hs : 0 ≤ f i * f j) :
      ∃ i j, i ≠ j ∧ 0 ≤ f i * f j ∧ (f i) ^ 2 ≤ (f j) ^ 2 := by
    rcases le_total ((f i) ^ 2) ((f j) ^ 2) with ho | ho
    · exact ⟨i, j, hij, hs, ho⟩
    · exact ⟨j, i, hij.symm, by simpa [mul_comm] using hs, ho⟩
  rcases hsign with h | h | h
  · exact hpair 0 1 (by decide) h
  · exact hpair 1 2 (by decide) h
  · exact hpair 0 2 (by decide) h

private lemma exists_off_line (s : Finset V) (hs : ¬ Collinear ℝ (s : Set V)) :
    ∃ p ∈ s, ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p ∉ line[ℝ, a, b] := by
  classical
  by_contra! h
  apply hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using collinear_empty ℝ V
  by_cases hall : ∀ b ∈ s, b = a
  · exact (collinear_singleton ℝ a).subset (by simpa using hall)
  push Not at hall
  obtain ⟨b, hb, hba⟩ := hall
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_line.mp (h p hp a ha b hb hba.symm)
  exact ⟨t, by simpa [vadd_eq_add, add_comm] using ht⟩

/-- A finite noncollinear subset of a real inner product space has an ordinary line. -/
theorem exists_ordinary_line (s : Finset V) (hs : ¬ Collinear ℝ (s : Set V)) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ p ∈ s, p ∈ line[ℝ, a, b] → p = a ∨ p = b := by
  classical
  let T := (s ×ˢ s ×ˢ s).filter
    (fun q : V × V × V => q.2.1 ≠ q.2.2 ∧ q.1 ∉ line[ℝ, q.2.1, q.2.2])
  have hT (p a b : V) : (p, a, b) ∈ T ↔
      p ∈ s ∧ a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ p ∉ line[ℝ, a, b] := by
    simp [T, and_assoc]
  obtain ⟨p, hp, a, ha, b, hb, hab, hpab⟩ := exists_off_line s hs
  have hne : T.Nonempty := ⟨(p, a, b), (hT p a b).mpr ⟨hp, ha, hb, hab, hpab⟩⟩
  obtain ⟨⟨p, a, b⟩, hmem, hmin⟩ :=
    T.exists_min_image (fun q => heightSq q.1 q.2.1 q.2.2) hne
  obtain ⟨hp, ha, hb, hab, hpab⟩ := (hT p a b).mp hmem
  refine ⟨a, ha, b, hb, hab, ?_⟩
  intro c hc hcL
  by_contra! h
  let q : Fin 3 → V := ![a, b, c]
  have hqS (i) : q i ∈ s := by fin_cases i <;> assumption
  have hqL (i) : q i ∈ line[ℝ, a, b] := by
    fin_cases i
    · exact left_mem_affineSpan_pair ℝ a b
    · exact right_mem_affineSpan_pair ℝ a b
    · exact hcL
  have hq : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  let f : Fin 3 → ℝ := fun i => ⟪q i - p, b - a⟫
  obtain ⟨i, j, hij, hsign, horder⟩ := same_side_pair f
  have hpj : p ≠ q j := fun he => hpab (he ▸ hqL j)
  have hnew : (q i, p, q j) ∈ T := (hT _ _ _).mpr
    ⟨hqS i, hp, hqS j, hpj, off_line hpab (hqL i) (hqL j) (fun he => hij (hq he))⟩
  exact (not_lt_of_ge (hmin _ hnew))
    (heightSq_lt hab hpab (hqL i) (hqL j) hsign horder)

end DiracMotzkinSeven.SylvesterGallai

namespace DiracMotzkinSeven

open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The distinct ordinary lines of a finite point set. The image removes duplicate lines. -/
private noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

open scoped Classical in
/-- Membership records two distinct points generating a line with exactly two incidences. -/
private theorem mem_ordinaryLines {s : Finset V} {L : AffineSubspace ℝ V} :
    L ∈ ordinaryLines s ↔
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L) ∧
        (s.filter fun p => p ∈ L).card = 2 := by
  classical
  simp only [ordinaryLines, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  aesop

/-- Sylvester–Gallai supplies an ordinary line for every noncollinear finite set. -/
private theorem ordinaryLines_nonempty {s : Finset V} (hs : ¬ Collinear ℝ (s : Set V)) :
    (ordinaryLines s).Nonempty := by
  classical
  obtain ⟨a, ha, b, hb, hab, h⟩ := SylvesterGallai.exists_ordinary_line s hs
  refine ⟨line[ℝ, a, b], mem_ordinaryLines.mpr ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩⟩
  have heq : (s.filter fun p => p ∈ line[ℝ, a, b]) = {a, b} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hp => h p hp.1 hp.2
    · intro hp
      rcases hp with hp | hp
      · subst p
        exact ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
      · subst p
        exact ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
  simp [heq, hab]


end

private noncomputable abbrev lineOf (p : Plane × Plane) := line[ℝ,p.1,p.2]
private noncomputable def cuts (s : Finset Plane) := s.offDiag.image lineOf
private noncomputable def onLine (s : Finset Plane) (L : AffineSubspace ℝ Plane) := s.filter (fun p => p ∈ L)

-- Five collinear points leave two outside. From one outside point, at most
-- one of its five lines through the collinear points also meets the other.
private lemma fiveOnLine {s : Finset Plane} (hs : s.card = 7)
    {u v : Plane} (hfive : (onLine s (line[ℝ,u,v])).card = 5) :
    3 ≤ (ordinaryLines s).card := by
  classical
  let L := line[ℝ,u,v]
  let A := onLine s L
  have sub : A ⊆ s := Finset.filter_subset ..
  have five : A.card = 5 := hfive
  have two : (s \ A).card = 2 := by rw [Finset.card_sdiff_of_subset sub,hs,five]
  obtain ⟨p,q,hpq,hrest⟩ := Finset.card_eq_two.mp two
  obtain ⟨ps,pA⟩ := Finset.mem_sdiff.mp (show p ∈ s \ A by simp [hrest])
  have pL : p ∉ L := fun h => pA (Finset.mem_filter.mpr ⟨ps,h⟩)
  let cross (a : Plane) := line[ℝ,p,a]
  have onlyOn (a z : Plane) (ha : a ∈ A) (hz : z ∈ A) (hz' : z ∈ cross a) : z = a := by
    by_contra ne
    have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp ha).2 ne
    have h₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne hz' (right_mem_affineSpan_pair ℝ p a) ne
    apply pL
    change p ∈ line[ℝ,u,v]
    rw [← (h₂.symm.trans h₁)]
    exact left_mem_affineSpan_pair ℝ p a
  have inj : (A : Set Plane).InjOn cross := by
    intro a ha b hb eq
    exact onlyOn b a hb ha (eq ▸ right_mem_affineSpan_pair ℝ p a)
  let good := (A.image cross).erase (line[ℝ,p,q])
  have four : 4 ≤ good.card := by
    have nimg : (A.image cross).card = 5 := (Finset.card_image_of_injOn inj).trans five
    simpa [good,nimg] using (Finset.pred_card_le_card_erase (s := A.image cross) (a := line[ℝ,p,q]))
  have incl : good ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨notpq,hin⟩ := Finset.mem_erase.mp hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hin
    have pa : p ≠ a := fun e => pA (e ▸ ha)
    have qnot : q ∉ cross a := by
      intro h
      exact notpq (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p a) h hpq).symm
    apply mem_ordinaryLines.mpr
    refine ⟨⟨p,ps,a,sub ha,pa,rfl⟩,?_⟩
    have eq : (s.filter fun z => z ∈ cross a) = {p,a} := by
      ext z
      constructor
      · intro hz
        obtain ⟨zs,zl⟩ := Finset.mem_filter.mp hz
        by_cases za : z ∈ A
        · simp [onlyOn a z ha za zl]
        · have zo := Finset.mem_sdiff.mpr ⟨zs,za⟩
          rw [hrest,Finset.mem_insert,Finset.mem_singleton] at zo
          rcases zo with rfl | rfl
          · simp
          · exact (qnot zl).elim
      · intro zm
        rcases Finset.mem_insert.mp zm with rfl | zm
        · exact Finset.mem_filter.mpr ⟨ps,left_mem_affineSpan_pair ..⟩
        · rw [Finset.mem_singleton.mp zm]
          exact Finset.mem_filter.mpr ⟨sub ha,right_mem_affineSpan_pair ..⟩
    rw [eq]
    simp [pa]
  exact (by omega : 3 ≤ 4).trans (four.trans (Finset.card_le_card incl))

private lemma noFive {s : Finset Plane} (hs : s.card = 7)
    (hc : ¬ Collinear ℝ (s : Set Plane))
    (no : ∀ L ∈ cuts s, (onLine s L).card ≠ 5) : 3 ≤ (ordinaryLines s).card := by
  classical
  let w (L : AffineSubspace ℝ Plane) := (onLine s L).card
  have fiber (L) (hL : L ∈ cuts s) :
      (s.offDiag.filter (fun p => lineOf p = L)) = (onLine s L).offDiag := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hL
    ext ⟨y,z⟩
    simp only [Finset.mem_filter,Finset.mem_offDiag,onLine,lineOf]
    constructor
    · rintro ⟨⟨hy,hz,ne⟩,eq⟩
      exact ⟨⟨hy,eq ▸ left_mem_affineSpan_pair ℝ _ _⟩,
        ⟨hz,eq ▸ right_mem_affineSpan_pair ℝ _ _⟩,ne⟩
    · rintro ⟨⟨hy,hyl⟩,⟨hz,hzl⟩,ne⟩
      exact ⟨⟨hy,hz,ne⟩,affineSpan_pair_eq_of_mem_of_mem_of_ne hyl hzl ne⟩
  have total : 42 = ∑ L ∈ cuts s, w L * (w L - 1) := by
    have count := Finset.card_eq_sum_card_image lineOf s.offDiag
    change s.offDiag.card = ∑ L ∈ cuts s, _ at count
    calc
      42 = s.offDiag.card := by simp [Finset.offDiag_card,hs]
      _ = _ := count
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [fiber l hl, Finset.offDiag_card]
        simp [w,Nat.mul_sub_left_distrib]
  have ordinary : (cuts s).filter (fun L => w L = 2) = ordinaryLines s := by
    ext L
    simp only [Finset.mem_filter, mem_ordinaryLines, cuts, Finset.mem_image, Finset.mem_offDiag,
      Prod.exists, and_assoc, exists_and_left]
    rfl
  have part := Finset.sum_filter_add_sum_filter_not (s := cuts s)
    (p := fun L => w L = 2) (f := fun L => w L * (w L - 1))
  have evenPart : ∑ L ∈ (cuts s).filter (fun L => w L = 2), w L * (w L - 1) =
      (ordinaryLines s).card * 2 := by
    rw [← ordinary]
    apply Finset.sum_const_nat
    intro l hl
    rw [(Finset.mem_filter.mp hl).2]
  have div : 3 ∣ ∑ L ∈ (cuts s).filter (fun L => ¬ w L = 2), w L * (w L - 1) := by
    apply Finset.dvd_sum
    intro l hl
    obtain ⟨hd,h₂⟩ := Finset.mem_filter.mp hl
    have h₅ : w l ≠ 5 := no l hd
    have hi : w l ≤ 7 := (Finset.card_filter_le ..).trans_eq hs
    generalize w l = k at *
    interval_cases k <;> first | contradiction | decide
  rw [evenPart,← total] at part
  have pos := (ordinaryLines_nonempty hc).card_pos
  omega

private lemma onLine_pair {s : Finset Plane} {L : AffineSubspace ℝ Plane}
    (hL : L ∈ ordinaryLines s) : ∃ a b : Plane,
      a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ line[ℝ, a, b] = L ∧ onLine s L = {a, b} := by
  classical
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := mem_ordinaryLines.mp hL
  refine ⟨a, b, ha, hb, hab, rfl, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
    · exact Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ..⟩
  · simp [onLine, hcard, hab]

private lemma ordinary_count_eq (s : Finset Plane) :
    (ordinaryLines s).card = OMA.S_wp_dirac_motzkin_conjecture.ordinaryLines s := by
  classical
  unfold OMA.S_wp_dirac_motzkin_conjecture.ordinaryLines
  refine Finset.card_nbij (fun L => (onLine s L : Set Plane)) ?_ ?_ ?_
  · intro L hL
    obtain ⟨a, b, ha, hb, hab, hline, hpair⟩ := onLine_pair hL
    dsimp only
    rw [hpair]
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [Finset.bind_def, Finset.pure_def, Finset.mem_sup, Finset.mem_singleton]
      have hsub : ({a, b} : Finset Plane) ⊆ s :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      exact ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨hsub, by simp [hab]⟩, rfl⟩
    intro r hr hc
    rw [Finset.coe_insert, Finset.coe_singleton] at hc
    have hrL : r ∈ line[ℝ, a, b] :=
      hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
    rw [← hpair]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hr, hline ▸ hrL⟩)
  · intro L hL K hK he
    obtain ⟨a, b, ha, hb, hab, hline, hpair⟩ := onLine_pair hL
    have hmem {p : Plane} (hp : p ∈ ({a,b} : Finset Plane)) : p ∈ K := by
      rw [← hpair, Finset.coe_injective he] at hp
      exact (Finset.mem_filter.mp hp).2
    obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp hK
    exact hline.symm.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (hmem (p := a) (by simp)) (hmem (p := b) (by simp)) hab)
  · intro T hT
    obtain ⟨hT, htest⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
    simp only [Finset.bind_def, Finset.pure_def, Finset.mem_sup, Finset.mem_singleton] at hT
    obtain ⟨U, hU, rfl⟩ := hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := hsub (by simp : a ∈ ({a,b} : Finset Plane))
    have hb := hsub (by simp : b ∈ ({a,b} : Finset Plane))
    have heq : onLine s (line[ℝ, a, b]) = {a,b} := by
      ext r
      constructor
      · intro hr
        obtain ⟨hrs, hrL⟩ := Finset.mem_filter.mp hr
        apply htest r hrs
        simpa using collinear_insert_of_mem_affineSpan_pair hrL
      · intro hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
        · exact Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ..⟩
    exact ⟨line[ℝ, a, b], mem_ordinaryLines.mpr
      ⟨⟨a, ha, b, hb, hab, rfl⟩, by change (onLine s _).card = 2; rw [heq]; simp [hab]⟩, congrArg (fun U : Finset Plane => (U : Set Plane)) heq⟩

end DiracMotzkinSeven

open DiracMotzkinSeven in
theorem OMA.solution : OMA.R_wp_dirac_motzkin_conjecture_R1.H2 := by
  classical
  intro s hc hs
  rw [← ordinary_count_eq]
  by_cases h : ∃ L ∈ cuts s, (onLine s L).card = 5
  · obtain ⟨L, hl, hf⟩ := h
    obtain ⟨⟨u,v⟩, _, rfl⟩ := Finset.mem_image.mp hl
    exact fiveOnLine hs hf
  · exact noFive hs hc (fun L hl hf => h ⟨L, hl, hf⟩)
