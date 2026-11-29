import TerminalBlock

/-! Selecting a set of terminal primes splits the unitary successor forest into
two closed colors. Valuations telescope separately on the selected descendants. -/
namespace OMA.UnitaryForest
open Finset

private def forestEdge (P : Finset ℕ) (p c : ℕ) : Prop := p∈P ∧ c∈P ∧ c∣p+1
private def reached (P R : Finset ℕ) (c : ℕ) : Prop :=
  ∃ r∈R, Relation.ReflTransGen (forestEdge P) r c

structure ForestPartition (P R F G : Finset ℕ) (z : ℕ) : Prop where
  left_ctx : Ctx F z
  right_ctx : Ctx G z
  disjoint : Disjoint F G
  union_eq : F∪G=P
  roots : R⊆F
  same_color : ∀ p∈P, ∀ c∈P, c∣p+1 → (p∈F ↔ c∈F)
  parent_iff : ∀ c∈F, (∃ p∈F, c∣p+1) ↔ c∉R

theorem color_partition {P R : Finset ℕ} {z : ℕ} (C : Ctx P z)
    (hz : z∉P) (hR : R⊆P) (hterm : ∀r∈R, ∀p∈P, ¬r∣p+1) :
    ∃ F G, ForestPartition P R F G z := by
  classical
  let F := P.filter (reached P R)
  let G := P.filter (fun q => ¬reached P R q)
  have equiv_color {p c : ℕ} (hp : p∈P) (hc : c∈P) (hd : c∣p+1) :
      reached P R p ↔ reached P R c := by
    constructor
    · rintro ⟨r,hr,ht⟩
      exact ⟨r,hr,ht.tail ⟨hp,hc,hd⟩⟩
    · rintro ⟨r,hr,ht⟩
      rcases ht.cases_tail with he|⟨q,hq,hqc⟩
      · exact (hterm r hr p hp (he ▸ hd)).elim
      · have he := C.unique c (C.primes c hc).1 (C.primes c hc).2
          (fun h => hz (h ▸ hc)) q hqc.1 p hp hqc.2.2 hd
        exact ⟨r,hr,he ▸ hq⟩
  have subctx (A : Finset ℕ) (hA : A⊆P)
      (hclose : ∀ p∈A, ∀ c∈P,c∣p+1 → c∈A) : Ctx A z := by
    refine ⟨C.hz,C.big,fun p hp => C.primes p (hA hp),?_,?_,?_⟩
    · intro c hc h2 hz p hp hd
      exact hclose p hp c (C.close c hc h2 hz p (hA hp) hd) hd
    · intro c hc h2 hz p hp q hq
      exact C.unique c hc h2 hz p (hA hp) q (hA hq)
    · intro c hc h2 hz p hp
      exact C.square c hc h2 hz p (hA hp)
  refine ⟨F,G,subctx F (filter_subset _ _) ?_,subctx G (filter_subset _ _) ?_,?_,?_,?_,?_,?_⟩
  · intro p hp c hc hd
    exact mem_filter.mpr ⟨hc,(equiv_color (mem_filter.mp hp).1 hc hd).mp (mem_filter.mp hp).2⟩
  · intro p hp c hc hd
    exact mem_filter.mpr ⟨hc,fun h => (mem_filter.mp hp).2 ((equiv_color (mem_filter.mp hp).1 hc hd).mpr h)⟩
  · exact disjoint_left.mpr fun p hp hq => (mem_filter.mp hq).2 ((mem_filter.mp hp).2)
  · ext p
    simp [F,G]
    tauto
  · intro r hr
    exact mem_filter.mpr ⟨hR hr,r,hr,.refl⟩
  · intro p hp c hc hd
    simpa [F,hp,hc] using equiv_color hp hc hd
  · intro c hc
    constructor
    · rintro ⟨p,hp,hd⟩ hr
      exact hterm c hr p (mem_filter.mp hp).1 hd
    · intro hn
      obtain ⟨r,hr,ht⟩ := (mem_filter.mp hc).2
      rcases ht.cases_tail with he|⟨p,hp,hpc⟩
      · exact (hn (he ▸ hr)).elim
      · exact ⟨p,mem_filter.mpr ⟨hpc.1,r,hr,hp⟩,hpc.2.2⟩

private theorem primeProduct_order {A : Finset ℕ} (hA : ∀ p∈A,p.Prime) (q : ℕ) :
    (∏ p∈A,p).factorization q = if q∈A then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun x hx => (hA x hx).ne_zero)]
  calc
    _ = ∑ p∈A, (if p=q then 1 else 0) := by
      apply sum_congr rfl
      intro p hp
      simp [(hA p hp).factorization,Finsupp.single_apply]
    _ = _ := by simp

private theorem succProduct_order {P R F G : Finset ℕ} {z : ℕ}
    (H : ForestPartition P R F G z) {q : ℕ} (hq : q.Prime) (h2 : q≠2) (hz : q≠z) :
    (∏ p∈F,(p+1)).factorization q = if q∈F ∧ q∉R then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p+1) (S:=F) (fun x _ => by omega)]
  by_cases h : q∈F ∧ q∉R
  · rw [if_pos h]
    obtain ⟨p,hp,hd⟩ := (H.parent_iff q h.1).mpr h.2
    rw [sum_eq_single p]
    · have hl : 0 < (p+1).factorization q := hq.factorization_pos_of_dvd (by omega) hd
      have hu : ¬ 2 ≤ (p+1).factorization q := fun he =>
        H.left_ctx.square q hq h2 hz p hp (by simpa [pow_two] using
          (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr he)
      exact Nat.le_antisymm (by omega) hl
    · intro b hb hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd'
      exact hne (H.left_ctx.unique q hq h2 hz b hb p hp hd' hd)
    · exact fun hn => (hn hp).elim
  · rw [if_neg h]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hqF := H.left_ctx.close q hq h2 hz p hp hd
    exact h ⟨hqF,(H.parent_iff q hqF).mp ⟨p,hp,hd⟩⟩

theorem ForestPartition.telescope {P R F G : Finset ℕ} {z : ℕ}
    (H : ForestPartition P R F G z) (hz : z∉P) :
    (∏ q∈R,q) * (∏ p∈F,(p+1)) =
    2^((∏ p∈F,(p+1)).factorization 2) * z^((∏ p∈F,(p+1)).factorization z) * (∏ p∈F,p) := by
  classical
  let S := ∏ p∈F,(p+1)
  have hF {q : ℕ} (hq : q∈F) := H.left_ctx.primes q hq
  have hR {q : ℕ} (hq : q∈R) := hF (H.roots hq)
  have hfn : (∏p∈F,p)≠0 := prod_ne_zero_iff.mpr fun p hp => (hF hp).1.ne_zero
  have hrn : (∏p∈R,p)≠0 := prod_ne_zero_iff.mpr fun p hp => (hR hp).1.ne_zero
  have hsn : S≠0 := by
    dsimp [S]
    exact (prod_ne_zero_iff (f:=fun p : ℕ => p+1)).mpr fun p _ => by omega
  have hz2 : z≠2 := by have := H.left_ctx.big; omega
  have hzr := H.left_ctx.hz
  have hzf : z∉F := fun hf => hz (H.union_eq ▸ mem_union_left G hf)
  have h2F : 2∉F := fun hf => (hF hf).2 rfl
  have h2R : 2∉R := fun hr => h2F (H.roots hr)
  have hzR : z∉R := fun hr => hzf (H.roots hr)
  change (∏q∈R,q)*S = 2^(S.factorization 2)*z^(S.factorization z)*(∏p∈F,p)
  apply Nat.eq_of_factorization_eq (mul_ne_zero hrn hsn)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hzr.ne_zero)) hfn)
  intro q
  rw [Nat.factorization_mul hrn hsn,Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hzr.ne_zero)) hfn,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hzr.ne_zero),Nat.prime_two.factorization_pow,hzr.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.single_apply,primeProduct_order (fun p hp => (hR hp).1),
    primeProduct_order (fun p hp => (hF hp).1)]
  by_cases hq2 : q=2
  · subst q
    simp [h2R,h2F,hz2]
  by_cases hqz : q=z
  · subst q
    simp [hzR,hzf,Ne.symm hz2]
  simp only [Ne.symm hq2,Ne.symm hqz,if_false,zero_add]
  by_cases hqp : q.Prime
  · have hs := succProduct_order H hqp hq2 hqz
    change S.factorization q = _ at hs
    rw [hs]
    by_cases hr : q∈R
    · simp [hr,H.roots hr]
    · by_cases hf : q∈F <;> simp [hr,hf]
  · have hs : S.factorization q=0 := Nat.factorization_eq_zero_of_not_prime S hqp
    have hr : q∉R := fun hm => hqp (hR hm).1
    have hf : q∉F := fun hm => hqp (hF hm).1
    simp [hs,hr,hf]

theorem ForestPartition.weight_eq {P R F G : Finset ℕ} {z : ℕ}
    (H : ForestPartition P R F G z) (hz : z∉P) :
    (∏ r∈R,(r:ℚ)) * (∏ p∈F,weight p) =
    2^((∏ p∈F,(p+1)).factorization 2) * (z:ℚ)^((∏ p∈F,(p+1)).factorization z) := by
  have he := congrArg (Nat.cast : ℕ → ℚ) (H.telescope hz)
  push_cast at he
  have hpos : (∏p∈F,(p:ℚ))≠0 := (prod_pos fun p hp => (by exact_mod_cast (H.left_ctx.primes p hp).1.pos)).ne'
  have hw : (∏p∈F,weight p) = (∏p∈F,((p:ℚ)+1))/(∏p∈F,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hn : (p:ℚ)≠0 := by exact_mod_cast (H.left_ctx.primes p hp).1.ne_zero
    unfold weight
    field_simp
  rw [hw,←mul_div_assoc,div_eq_iff hpos]
  exact he

theorem ForestPartition.two_order_pos {P R F G : Finset ℕ} {z : ℕ}
    (H : ForestPartition P R F G z) (hr : R.Nonempty) :
    0 < (∏p∈F,(p+1)).factorization 2 := by
  obtain ⟨r,hr⟩ := hr
  have hf := H.roots hr
  obtain ⟨hpr,hr2⟩ := H.left_ctx.primes r hf
  have h2 : 2∣r+1 := by obtain ⟨b,hb⟩ := hpr.odd_of_ne_two hr2; exact ⟨b+1,by omega⟩
  apply Nat.prime_two.factorization_pos_of_dvd
  · exact (prod_ne_zero_iff (f:=fun p : ℕ => p+1)).mpr fun p _ => by omega
  · exact h2.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hf)

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.color_partition
#print axioms OMA.UnitaryForest.ForestPartition.telescope
