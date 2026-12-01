import OMAStatements.S_mo_365463

/-!
The full twist on `k+1` strands has degree `k(k+1)` and is central. A
representation on ordered pairs proves that every central braid has degree
congruent to zero modulo the same number. A surjective homomorphism sends the
center into the center and induces a primitive degree map on the source.
-/

open OMA.S_mo_365463

namespace MO365463

def gen {k : ℕ} (i : Fin k) : BraidGroup (k + 1) := PresentedGroup.of i

lemma gen_comm {k : ℕ} (i j : Fin k) (h : i.val + 2 ≤ j.val) :
    Commute (gen i) (gen j) := by
  have hr : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators (k+1) := ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  show gen i * gen j = gen j * gen i
  simpa only [gen, PresentedGroup.of, map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem hr

lemma gen_braid {k : ℕ} (i j : Fin k) (h : i.val + 1 = j.val) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  have hr : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈
      artinRelators (k+1) := ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  simpa only [gen, PresentedGroup.of, map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem hr

def letter (k i : ℕ) : BraidGroup (k+1) := if hi : i < k then gen ⟨i,hi⟩ else 1

lemma letter_comm {k i j : ℕ} (hj : j < k) (h : i + 2 ≤ j) :
    Commute (letter k i) (letter k j) := by
  have hi : i < k := by omega
  simpa [letter, hi, hj] using gen_comm (⟨i,hi⟩ : Fin k) ⟨j,hj⟩ h

lemma letter_braid {k i : ℕ} (h : i + 1 < k) :
    letter k i * letter k (i+1) * letter k i =
    letter k (i+1) * letter k i * letter k (i+1) := by
  have hi : i < k := by omega
  simpa [letter, hi, h] using gen_braid (⟨i,hi⟩ : Fin k) ⟨i+1,h⟩ rfl

def word (k start len : ℕ) : BraidGroup (k+1) :=
  ((List.range' start len).map (letter k)).prod

lemma word_zero (k s : ℕ) : word k s 0 = 1 := rfl

lemma word_one (k s : ℕ) : word k s 1 = letter k s := by simp [word, List.range']

lemma word_append (k s a b : ℕ) :
    word k s (a+b) = word k s a * word k (s+a) b := by
  have hr : List.range' s a ++ List.range' (s+a) b = List.range' s (a+b) := by
    convert List.range'_append using 2
    simp
  unfold word
  rw [← hr, List.map_append, List.prod_append]

lemma word_cons (k s len : ℕ) :
    word k s (len+1) = letter k s * word k (s+1) len := by
  rw [show len+1 = 1+len by omega, word_append, word_one]

lemma word_snoc (k s len : ℕ) :
    word k s (len+1) = word k s len * letter k (s+len) := by
  rw [word_append, word_one]

lemma commute_with_right_word {k i s len : ℕ} (hs : i+2 ≤ s) (h : s+len ≤ k) :
    Commute (letter k i) (word k s len) := by
  induction len generalizing s with
  | zero => simp [word_zero]
  | succ len ih =>
    rw [word_cons]
    exact (letter_comm (by omega) hs).mul_right (ih (s:=s+1) (by omega) (by omega))

lemma commute_with_left_word {k i s len : ℕ} (hi : i < k) (h : s+len+1 ≤ i) :
    Commute (word k s len) (letter k i) := by
  induction len generalizing s with
  | zero => simp [word_zero]
  | succ len ih =>
    rw [word_cons]
    exact (letter_comm hi (by omega)).mul_left (ih (s:=s+1) (by omega))

def turn (k : ℕ) : BraidGroup (k+1) := word k 0 k

lemma turn_slide {k i : ℕ} (hi : i+1 < k) :
    turn k * letter k i = letter k (i+1) * turn k := by
  let a := word k 0 i
  let b := word k (i+2) (k-(i+2))
  have hw : turn k = a * (letter k i * letter k (i+1) * b) := by
    unfold turn
    calc
      word k 0 k = word k 0 (i + ((k-(i+2)+1)+1)) := by
        congr 1
        omega
      _ = _ := by
        rw [word_append, Nat.zero_add, word_cons, word_cons]
        simp [a, b, mul_assoc]
  rw [hw]
  have hb : b * letter k i = letter k i * b :=
    (commute_with_right_word (k:=k) (i:=i) (s:=i+2) (len:=k-(i+2)) (by omega) (by omega)).eq.symm
  have ha : a * letter k (i+1) = letter k (i+1) * a :=
    (commute_with_left_word (k:=k) (i:=i+1) (s:=0) (len:=i) hi (by omega)).eq
  calc
    a * (letter k i * letter k (i+1) * b) * letter k i =
        a * ((letter k i * letter k (i+1)) * (b * letter k i)) := by group
    _ = a * ((letter k i * letter k (i+1) * letter k i) * b) := by rw [hb]; group
    _ = a * ((letter k (i+1) * letter k i * letter k (i+1)) * b) := by rw [letter_braid hi]
    _ = (a * letter k (i+1)) * (letter k i * letter k (i+1) * b) := by group
    _ = letter k (i+1) * (a * (letter k i * letter k (i+1) * b)) := by rw [ha]; group

lemma turn_slide_word {k s len : ℕ} (h : s+len < k) :
    turn k * word k s len = word k (s+1) len * turn k := by
  induction len generalizing s with
  | zero => simp [word_zero]
  | succ len ih =>
    rw [word_cons, word_cons]
    calc
      turn k * (letter k s * word k (s+1) len) =
          (turn k * letter k s) * word k (s+1) len := by group
      _ = letter k (s+1) * (turn k * word k (s+1) len) := by rw [turn_slide (by omega)]; group
      _ = (letter k (s+1) * word k (s+1+1) len) * turn k := by rw [ih (by omega)]; group

lemma turn_twice_last {k : ℕ} (hk : 0 < k) :
    turn k ^ 2 * letter k (k-1) = letter k 0 * turn k ^ 2 := by
  have hprefix : turn k = word k 0 (k-1) * letter k (k-1) := by
    change word k 0 k = _
    calc
      word k 0 k = word k 0 (k-1+1) := congrArg (word k 0) (by omega)
      _ = _ := by simp [word_snoc]
  have htail : turn k = letter k 0 * word k 1 (k-1) := by
    change word k 0 k = _
    calc
      word k 0 k = word k 0 (k-1+1) := congrArg (word k 0) (by omega)
      _ = _ := by simp [word_cons]
  have hslide := turn_slide_word (k:=k) (s:=0) (len:=k-1) (by omega)
  norm_num at hslide
  have hh : turn k ^ 2 = word k 1 (k-1) * turn k * letter k (k-1) := by
    rw [pow_two]
    calc
      turn k * turn k = (turn k * word k 0 (k-1)) * letter k (k-1) := by
        rw [mul_assoc, ← hprefix]
      _ = _ := by rw [hslide]
  calc
    turn k ^ 2 * letter k (k-1) = (letter k 0 * word k 1 (k-1)) *
        turn k * letter k (k-1) := by rw [← htail, pow_two]
    _ = letter k 0 * turn k ^ 2 := by rw [hh]; group

lemma turn_pow_slide {k i : ℕ} (hi : i < k) :
    turn k ^ i * letter k 0 = letter k i * turn k ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    calc
      turn k * turn k ^ i * letter k 0 =
          turn k * (letter k i * turn k ^ i) := by rw [mul_assoc, ih (by omega)]
      _ = letter k (i+1) * (turn k * turn k ^ i) := by
        rw [← mul_assoc, turn_slide (by omega), mul_assoc]

lemma central_twist {k : ℕ} (hk : 0 < k) :
    turn k ^ (k+1) ∈ Subgroup.center (BraidGroup (k+1)) := by
  have h0 : Commute (turn k ^ (k+1)) (letter k 0) := by
    show turn k ^ (k+1) * letter k 0 = letter k 0 * turn k ^ (k+1)
    have hexp : turn k ^ (k+1) = turn k ^ 2 * turn k ^ (k-1) :=
      (congrArg (fun e : ℕ => turn k ^ e) (by omega)).trans (pow_add _ _ _)
    rw [hexp]
    calc
      turn k ^ 2 * turn k ^ (k-1) * letter k 0 =
          turn k ^ 2 * (letter k (k-1) * turn k ^ (k-1)) :=
        by rw [mul_assoc, turn_pow_slide (by omega)]
      _ = _ := by rw [← mul_assoc, turn_twice_last hk]; group
  have hgen (i : Fin k) : Commute (turn k ^ (k+1)) (gen i) := by
    have hconj : gen i = turn k ^ i.val * letter k 0 * (turn k ^ i.val)⁻¹ := by
      rw [turn_pow_slide i.isLt, mul_inv_cancel_right, letter, dif_pos i.isLt]
    rw [hconj]
    have hpow : Commute (turn k ^ (k+1)) (turn k ^ i.val) :=
      (Commute.refl (turn k)).pow_pow _ _
    exact (hpow.mul_right h0).mul_right hpow.inv_right
  rw [Subgroup.mem_center_iff]
  intro x
  have hx := PresentedGroup.generated_by _ (Subgroup.centralizer {turn k ^ (k+1)})
    (fun i => Subgroup.mem_centralizer_singleton_iff.mpr (hgen i).eq.symm) x
  exact Subgroup.mem_centralizer_singleton_iff.mp hx

end MO365463

open OMA.S_mo_365463 Equiv

namespace MO365463.Crossings

abbrev Ordered (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : Ordered n := ⟨(a,b),h⟩

abbrev Counts (n : ℕ) := Multiplicative (Ordered n → ℤ)

def onPairs {n : ℕ} (s : Perm (Fin n)) : Perm (Ordered n) :=
  (prodCongr s s).subtypeEquiv (by
    rintro ⟨a,b⟩
    change a ≠ b ↔ s a ≠ s b
    exact s.injective.ne_iff.symm)

@[simp] lemma onPairs_pair {n : ℕ} (s : Perm (Fin n)) (a b : Fin n) (h : a ≠ b) :
    onPairs s (pair a b h) = pair (s a) (s b) (s.injective.ne h) := rfl

@[simp] lemma onPairs_one {n : ℕ} (p : Ordered n) : onPairs 1 p = p := by
  apply Subtype.ext
  rfl

@[simp] lemma onPairs_mul {n : ℕ} (s t : Perm (Fin n)) (p : Ordered n) :
    onPairs (s*t) p = onPairs s (onPairs t p) := rfl

def relabel {n : ℕ} : Perm (Fin n) →* MulAut (Counts n) where
  toFun s :=
    { toFun := fun f => Multiplicative.ofAdd (fun p => f.toAdd (onPairs s⁻¹ p))
      invFun := fun f => Multiplicative.ofAdd (fun p => f.toAdd (onPairs s p))
      left_inv := fun f => by
        change (fun p => f.toAdd (onPairs s⁻¹ (onPairs s p))) = f.toAdd
        funext p
        rw [← onPairs_mul, inv_mul_cancel, onPairs_one]
      right_inv := fun f => by
        change (fun p => f.toAdd (onPairs s (onPairs s⁻¹ p))) = f.toAdd
        funext p
        rw [← onPairs_mul, mul_inv_cancel, onPairs_one]
      map_mul' := fun f g => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    change (fun p => f.toAdd (onPairs (1 : Perm (Fin n))⁻¹ p)) = f.toAdd
    funext p
    simp
  map_mul' := by
    intro s t
    apply MulEquiv.ext
    intro f
    change (fun p => f.toAdd (onPairs (s*t)⁻¹ p)) =
      (fun p => f.toAdd (onPairs t⁻¹ (onPairs s⁻¹ p)))
    funext p
    rw [mul_inv_rev, onPairs_mul]

abbrev Diagram (n : ℕ) := Counts n ⋊[relabel] Perm (Fin n)

def unit {n : ℕ} (p : Ordered n) : Counts n :=
  Multiplicative.ofAdd (fun q => if q = p then 1 else 0)

lemma relabel_unit {n : ℕ} (s : Perm (Fin n)) (p : Ordered n) :
    relabel s (unit p) = unit (onPairs s p) := by
  change (fun q => if onPairs s⁻¹ q = p then (1:ℤ) else 0) =
    (fun q => if q = onPairs s p then (1:ℤ) else 0)
  funext q
  congr 1
  apply propext
  constructor
  · intro h
    have hh := congrArg (onPairs s) h
    rwa [← onPairs_mul, mul_inv_cancel, onPairs_one] at hh
  · rintro rfl
    rw [← onPairs_mul, inv_mul_cancel, onPairs_one]

def edge {n : ℕ} (a b : Fin n) (h : a ≠ b) : Diagram n :=
  ⟨unit (pair a b h), swap a b⟩

lemma edge_disjoint {n : ℕ} {a b c d : Fin n} (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    edge a b ab * edge c d cd = edge c d cd * edge a b ab := by
  apply SemidirectProduct.ext
  · simp only [edge, SemidirectProduct.mul_left, relabel_unit, onPairs_pair]
    have hc : swap a b c = c := swap_apply_of_ne_of_ne ac.symm bc.symm
    have hd : swap a b d = d := swap_apply_of_ne_of_ne ad.symm bd.symm
    have ha : swap c d a = a := swap_apply_of_ne_of_ne ac ad
    have hb : swap c d b = b := swap_apply_of_ne_of_ne bc bd
    have hcd : pair (swap a b c) (swap a b d) ((swap a b).injective.ne cd) = pair c d cd := by
      apply Subtype.ext
      exact Prod.ext hc hd
    have hab : pair (swap c d a) (swap c d b) ((swap c d).injective.ne ab) = pair a b ab := by
      apply Subtype.ext
      exact Prod.ext ha hb
    rw [hcd, hab]
    exact mul_comm _ _
  · simp only [edge, SemidirectProduct.mul_right]
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne ac.symm bc.symm,
      swap_apply_of_ne_of_ne ad.symm bd.symm]

lemma edge_adjacent {n : ℕ} {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    edge a b ab * edge b c bc * edge a b ab = edge b c bc * edge a b ab * edge b c bc := by
  apply SemidirectProduct.ext
  · simp only [edge, SemidirectProduct.mul_left, SemidirectProduct.mul_right, relabel_unit,
      onPairs_pair, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne ac.symm bc.symm, swap_apply_of_ne_of_ne ab ac]
    ac_rfl
  · simp only [edge, SemidirectProduct.mul_right]
    calc
      swap a b * swap b c * swap a b = swap a c := by
        simpa only [swap_comm b a, swap_comm c b] using
          (swap_mul_swap_mul_swap (x:=c) (y:=b) (z:=a) bc.symm ac.symm)
      _ = swap b c * swap a b * swap b c := by
        simpa only [swap_comm c a] using
          (swap_mul_swap_mul_swap (x:=a) (y:=b) (z:=c) ab ac).symm

def diagramGen {k : ℕ} (i : Fin k) : Diagram (k+1) :=
  edge i.castSucc i.succ (by intro h; exact Nat.succ_ne_self _ (congrArg Fin.val h).symm)

def diagram (k : ℕ) : BraidGroup (k+1) →* Diagram (k+1) := by
  apply PresentedGroup.toGroup (f := diagramGen)
  intro r hr
  obtain ⟨i, j, h | h⟩ := hr
  · obtain ⟨h, rfl⟩ := h
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    apply edge_disjoint <;> intro he <;> have he' := congrArg Fin.val he <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at he' <;> omega
  · obtain ⟨h, rfl⟩ := h
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    have he : i.succ = j.castSucc := Fin.ext h
    unfold diagramGen
    have hsep : i.castSucc ≠ j.succ := by
      intro he'
      have hv := congrArg Fin.val he'
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have rule {a b b' c : Fin (k+1)} (hh : b = b') (ab : a ≠ b) (bc : b' ≠ c) (ac : a ≠ c) :
        edge a b ab * edge b' c bc * edge a b ab = edge b' c bc * edge a b ab * edge b' c bc := by
      subst b'
      exact edge_adjacent ab ac bc
    exact rule he _ _ hsep

end MO365463.Crossings
open OMA.S_mo_365463 Equiv

namespace MO365463

open Crossings

@[simp] lemma diagram_gen {k : ℕ} (i : Fin k) : diagram k (gen i) = diagramGen i := by
  unfold diagram gen
  exact PresentedGroup.toGroup.of _

def perm (k : ℕ) : BraidGroup (k+1) →* Perm (Fin (k+1)) where
  toFun x := (diagram k x).right
  map_one' := by simp
  map_mul' x y := by simp

lemma perm_surjective (k : ℕ) : Function.Surjective (perm k) := by
  have h : Submonoid.closure (Set.range fun i : Fin k => swap i.castSucc i.succ) ≤ MonoidHom.mrange (perm k) := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨gen i, by simp [perm, diagramGen, edge]⟩
  intro p
  apply h
  rw [Perm.mclosure_swap_castSucc_succ]
  trivial

def sumCrossings (n : ℕ) : Diagram n →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (∑ p : Ordered n, x.left.toAdd p)
  map_one' := by change Multiplicative.ofAdd (∑ _p : Ordered n, (0:ℤ)) = 1; simp
  map_mul' x y := by
    change (∑ p : Ordered n, (x.left.toAdd p + y.left.toAdd (onPairs x.right⁻¹ p))) =
      (∑ p : Ordered n, x.left.toAdd p) + ∑ p : Ordered n, y.left.toAdd p
    rw [Finset.sum_add_distrib, Equiv.sum_comp]

def degree (k : ℕ) : BraidGroup (k+1) →* Multiplicative ℤ :=
  (sumCrossings (k+1)).comp (diagram k)

@[simp] lemma degree_gen {k : ℕ} (i : Fin k) : (degree k (gen i)).toAdd = 1 := by
  simp [degree, sumCrossings, diagramGen, edge, unit]

lemma degree_onto {k : ℕ} (hk : 0 < k) : Function.Surjective (degree k) := by
  intro y
  refine ⟨(gen ⟨0,hk⟩) ^ y.toAdd, ?_⟩
  change (degree k ((gen ⟨0,hk⟩) ^ y.toAdd)).toAdd = y.toAdd
  rw [map_zpow, toAdd_zpow, degree_gen, smul_eq_mul, mul_one]

lemma degree_word {k start len : ℕ} (h : start+len ≤ k) :
    (degree k (word k start len)).toAdd = len := by
  induction len generalizing start with
  | zero => simp [word_zero]
  | succ len ih =>
    rw [word_cons, map_mul, toAdd_mul, ih (by omega)]
    have hlt : start < k := by omega
    simp [letter, dif_pos hlt, add_comm]

lemma ordered_card (k : ℕ) : Fintype.card (Ordered (k+1)) = (k+1)*k := by
  let e : {p : Fin (k+1) × Fin (k+1) // p.1 = p.2} ≃ Fin (k+1) :=
    ⟨fun p => p.1.1, fun i => ⟨(i,i),rfl⟩,
      fun p => Subtype.ext (Prod.ext rfl p.2), fun _ => rfl⟩
  change Fintype.card {p : Fin (k+1) × Fin (k+1) // ¬ p.1 = p.2} = _
  rw [Fintype.card_subtype_compl, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.mul_succ, Nat.add_sub_cancel]

lemma perm_center_trivial {n : ℕ} (hn : 3 ≤ n) {p : Perm (Fin n)}
    (h : ∀ q : Perm (Fin n), q*p = p*q) : p = 1 := by
  apply Equiv.ext
  intro a
  change p a = a
  by_contra ha
  have hne : p a ≠ a := ha
  have hc : ({a, p a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_pair hne.symm, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have hh := congrArg (fun q : Perm (Fin n) => q a) (h (swap (p a) b))
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hne.symm (Ne.symm hb.1)] at hh
  exact hb.2 hh

lemma pair_transitive {n : ℕ} (p q : Ordered n) :
    ∃ s : Perm (Fin n), onPairs s p = q := by
  rcases p with ⟨⟨a,b⟩,hab⟩
  rcases q with ⟨⟨c,d⟩,hcd⟩
  let s := swap a c
  have ha : s a = c := swap_apply_left a c
  have hb : s b ≠ c := fun he => hab (s.injective (ha.trans he.symm))
  let t := swap (s b) d
  refine ⟨t*s, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change t (s a) = c
    rw [ha]
    exact swap_apply_of_ne_of_ne hb.symm hcd
  · exact swap_apply_left (s b) d

lemma central_degree {k : ℕ} (hk : 2 ≤ k) {z : BraidGroup (k+1)}
    (hz : z ∈ Subgroup.center (BraidGroup (k+1))) :
    ((k+1)*k : ℤ) ∣ (degree k z).toAdd := by
  have hσ : (diagram k z).right = 1 := by
    apply perm_center_trivial (by omega)
    intro p
    obtain ⟨t, rfl⟩ := perm_surjective k p
    simpa [perm] using congrArg (perm k) (Subgroup.mem_center_iff.mp hz t)
  have hinv (p : Perm (Fin (k+1))) : relabel p (diagram k z).left = (diagram k z).left := by
    obtain ⟨t, ht⟩ := perm_surjective k p
    change (diagram k t).right = p at ht
    have he := congrArg (fun x => (diagram k x).left) (Subgroup.mem_center_iff.mp hz t)
    simp only [map_mul, SemidirectProduct.mul_left, ht, hσ, map_one, MulAut.one_apply] at he
    exact mul_left_cancel (he.trans (mul_comm _ _))
  let q₀ : Ordered (k+1) := pair ⟨0,by omega⟩ ⟨1,by omega⟩ (fun h => by
    have hv := congrArg Fin.val h
    contradiction)
  let f := (diagram k z).left.toAdd
  have hf (q : Ordered (k+1)) : f q = f q₀ := by
    obtain ⟨p,hp⟩ := pair_transitive q₀ q
    have he := congrArg (fun x : Counts (k+1) => x.toAdd (onPairs p q₀)) (hinv p)
    change f (onPairs p⁻¹ (onPairs p q₀)) = f (onPairs p q₀) at he
    rw [← onPairs_mul, inv_mul_cancel, onPairs_one, hp] at he
    exact he.symm
  refine ⟨f q₀, ?_⟩
  change (∑ q : Ordered (k+1), f q) = ((k+1)*k : ℤ) * f q₀
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, ordered_card, nsmul_eq_mul]
  push_cast
  rfl

def scale (a : ℤ) : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x.toAdd * a)
  map_one' := by change Multiplicative.ofAdd ((0:ℤ)*a) = 1; simp
  map_mul' x y := by
    apply Multiplicative.ext
    simp only [toAdd_mul, toAdd_ofAdd, add_mul]

lemma any_degree {k : ℕ} (h : BraidGroup (k+1) →* Multiplicative ℤ) :
    ∃ a : ℤ, h = (scale a).comp (degree k) := by
  let a := (h (letter k 0)).toAdd
  refine ⟨a, PresentedGroup.ext fun i => ?_⟩
  have hc (j : ℕ) (hj : j < k) : (h (letter k j)).toAdd = a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he := congrArg (fun x => (h x).toAdd) (letter_braid (k:=k) (i:=j) hj)
      simp only [map_mul, toAdd_mul] at he
      linarith [ih (by omega)]
  apply Multiplicative.ext
  simp only [MonoidHom.comp_apply, scale, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  change (h (gen i)).toAdd = (degree k (gen i)).toAdd * a
  rw [degree_gen, one_mul]
  simpa [letter, i.isLt] using hc i.val i.isLt

end MO365463

open MO365463

theorem OMA.solution : type_of% @OMA.S_mo_365463.main := by
  intro m n hm hmn
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      rintro ⟨φ, hφ⟩
      let h := (degree n).comp φ
      obtain ⟨a, ha⟩ := any_degree h
      obtain ⟨y, hy⟩ := (degree_onto (k:=n) (by omega)).comp hφ (Multiplicative.ofAdd 1)
      have hunit : (degree m y).toAdd * a = 1 := by
        change h y = Multiplicative.ofAdd 1 at hy
        rw [ha] at hy
        simpa [scale, mul_comm] using congrArg Multiplicative.toAdd hy
      let z := turn m ^ (m+1)
      have hz : φ z ∈ Subgroup.center (BraidGroup (n+1)) := by
        rw [Subgroup.mem_center_iff]
        intro t
        obtain ⟨s,rfl⟩ := hφ t
        simpa only [map_mul] using congrArg φ (Subgroup.mem_center_iff.mp (central_twist (by omega)) s)
      obtain ⟨d,hd⟩ := central_degree (k:=n) (by omega) hz
      change (h z).toAdd = _ at hd
      rw [ha] at hd
      have hd' : (degree m z).toAdd * a = ((n+1)*n : ℤ) * d := by
        simpa [scale, mul_comm] using hd
      have htw : (degree m z).toAdd = ((m+1)*m : ℤ) := by
        change (degree m (turn m ^ (m+1))).toAdd = _
        rw [map_pow, toAdd_pow, turn, degree_word (by simp)]
        simp
      rw [htw] at hd'
      have hdvd : ((n+1)*n : ℤ) ∣ ((m+1)*m : ℤ) := by
        refine ⟨d*(degree m y).toAdd, ?_⟩
        calc
          ((m+1)*m : ℤ) = (((m+1)*m : ℤ)*a)*(degree m y).toAdd := by
            rw [mul_assoc, mul_comm a, hunit, mul_one]
          _ = _ := by rw [hd']; ring
      have mpos : 0 < m := by omega
      have hle := Int.le_of_dvd (by positivity : 0 < ((m+1)*m : ℤ)) hdvd
      have hltN : (m+1)*m < (n+1)*n :=
        (Nat.mul_lt_mul_of_pos_right (by omega : m+1 < n+1) mpos).trans_le
          (Nat.mul_le_mul_left _ (by omega))
      have hlt : ((m+1)*m : ℤ) < ((n+1)*n : ℤ) := by exact_mod_cast hltN
      omega
