import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Kernel companions for the repeated-base reciprocal-mass certificate.
CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. The unitary factor product
is the registered contribution of @adammcarter. -/
namespace CurioSAI.NoThree
open Finset OMA.R_Erdos1052_erdos_1052_R1
open scoped Classical

def simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
structure ExceptionalGraph (X E : Finset ℕ) : Prop where
  pr : ∀p∈X,p.Prime ∧ Odd p
  bases : ∀q∈E,q.Prime
  closed : ∀q,q.Prime → q≠2 → q∉E → ∀p∈X,q∣p+1 → q∈X
  unique : ∀q∈X,∀p∈X,∀r∈X,q∣p+1 → q∣r+1 → p=r

def repeated (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p)

theorem repeated_spec {n : ℕ} (hn : n≠0) (p : ℕ) :
    p∈repeated n ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
  constructor
  · rintro h
    obtain ⟨om,e⟩:=mem_filter.mp h
    obtain ⟨ne,pm⟩:=mem_erase.mp om
    have pr:=Nat.prime_of_mem_primeFactors pm
    exact ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
  · rintro ⟨pr,ne,sq⟩
    have hi:=(pr.pow_dvd_iff_le_factorization hn).mp sq
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn⟩⟩,hi⟩

private theorem simple_data {n p : ℕ} (h : p∈simple n) :
    p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
  obtain ⟨m,e⟩:=mem_filter.mp h
  exact ⟨(mem_erase.mp m).2,(mem_erase.mp m).1,e⟩

theorem simple_base_graph {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ExceptionalGraph (simple n) (repeated n) ∧ ∀c∈simple n,∀p∈simple n,¬c*c∣p+1 := by
  have order (c : ℕ) (cm : c∈simple n) :
      (∑p∈n.primeFactors,(1+p^n.factorization p).factorization c)=1 := by
    obtain ⟨_,c2,ce⟩:=simple_data cm
    rw [←Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_apply,if_neg (Ne.symm c2),zero_add,ce]
  have term {p c : ℕ} (hp : p∈simple n) :
      (1+p^n.factorization p).factorization c=(p+1).factorization c := by
    rw [(simple_data hp).2.2,pow_one,add_comm]
  have succdiv {p : ℕ} (hp : p∈simple n) : p+1∣2*n := by
    rw [←prod_eq_two_mul hn]
    have dv:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) (simple_data hp).1
    simpa only [(simple_data hp).2.2,pow_one,Nat.add_comm 1 p] using dv
  refine ⟨⟨fun p m => ?_,fun q m => ((repeated_spec hn.2.ne' q).mp m).1,?_,?_⟩,?_⟩
  · obtain ⟨pm,p2,_⟩:=simple_data m
    have pr:=Nat.prime_of_mem_primeFactors pm
    exact ⟨pr,pr.odd_of_ne_two p2⟩
  · intro q qp q2 qc p pm dv
    have qn:= (qp.odd_of_ne_two q2).coprime_two_left.symm.dvd_of_dvd_mul_left (dv.trans (succdiv pm))
    have mem:=Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
    have val:=qp.factorization_pos_of_dvd hn.2.ne' qn
    have no : ¬2≤n.factorization q := fun h => qc (mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,h⟩)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,by omega⟩
  · intro c cm p pm q qm cp cq
    by_contra ne
    have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by simp [insert_subset_iff,(simple_data pm).1,(simple_data qm).1]
    let f:=fun p : ℕ => (1+p^n.factorization p).factorization c
    have le:=sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
    simp [ne,f,order c cm,term pm,term qm] at le
    have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
    have a : 0<(p+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cp
    have b : 0<(q+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cq
    omega
  · intro c cm p pm dvd
    have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
    have two : 2≤(p+1).factorization c := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (show c^2∣p+1 by simpa [pow_two] using dvd)
    have le:=single_le_sum (f:=fun q : ℕ => (1+q^n.factorization q).factorization c)
      (fun _ _ => Nat.zero_le _) (simple_data pm).1
    rw [term pm,order c cm] at le
    omega

noncomputable def basal (X : Finset ℕ) : Finset ℕ := X.filter (fun p => ∀q∈X,¬q∣p+1)
theorem leaf_smooth {X E : Finset ℕ} (C : ExceptionalGraph X E) {b : ℕ} (bm : b∈basal X) :
    (b+1).primeFactors⊆insert 2 E := by
  obtain ⟨inX,leaf⟩:=mem_filter.mp bm
  intro q hq
  have pr:=Nat.prime_of_mem_primeFactors hq
  have dv:=Nat.dvd_of_mem_primeFactors hq
  by_contra miss
  obtain ⟨q2,qe⟩:=not_or.mp (mt mem_insert.mpr miss)
  exact leaf q (C.closed q pr q2 qe b inX dv) dv

/-- A nonnegative cost for continuation above a vertex may be charged to a
distinct child, whenever the vertex has a child. -/
theorem general_leaf_budget {X E : Finset ℕ} (G : ExceptionalGraph X E)
    (cost P : ℕ → ℝ) (positive : ∀q∈X,0≤P q)
    (edge : ∀p∈X,∀q∈X,q∣p+1 → cost p+P p≤P q) :
    (∑p∈X,cost p)≤∑p∈basal X,(cost p+P p) := by
  classical
  let L := basal X
  let Y := X\L
  have incl : L⊆X := filter_subset _ _
  have children (p : ℕ) (m : p∈Y) : ∃q∈X,q∣p+1 := by
    obtain ⟨pm,notL⟩:=Finset.mem_sdiff.mp m
    by_contra! no
    exact notL (mem_filter.mpr ⟨pm,no⟩)
  let child (p : ℕ) := if h : p∈Y then (children p h).choose else 0
  have defn (p : ℕ) (m : p∈Y) : child p∈X ∧ child p∣p+1 := by
    simp only [child,dif_pos m];exact (children p m).choose_spec
  have inject : Set.InjOn child Y := by
    intro p pm q qm eq
    exact G.unique _ (defn p pm).1 p (Finset.mem_sdiff.mp pm).1 q (Finset.mem_sdiff.mp qm).1
      (defn p pm).2 (eq ▸ (defn q qm).2)
  have bound : (∑p∈Y,(cost p+P p))≤∑p∈X,P p := calc
    _ ≤ ∑p∈Y,P (child p) := sum_le_sum (fun p pm => edge p (Finset.mem_sdiff.mp pm).1
      _ (defn p pm).1 (defn p pm).2)
    _ = ∑q∈Y.image child,P q := (sum_image inject).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro q qm;obtain ⟨p,pm,rfl⟩:=mem_image.mp qm;exact (defn p pm).1)
      (fun i h _ => positive i h)
  rw [sum_add_distrib] at bound
  rw [←sum_sdiff (f:=P) incl] at bound
  change _≤∑p∈L,(cost p+P p)
  rw [sum_add_distrib,←sum_sdiff (f:=cost) incl]
  change (∑p∈Y,cost p)+(∑p∈L,cost p)≤_
  dsimp only [Y] at *
  linarith


/-- Test a known initial segment of exceptional bases down the successor
forest. Every smaller prime divisor of p+1 which cannot be exceptional
must itself be a permissible simple vertex at the previous depth. -/
def admissible (B : Finset ℕ) (cut : ℕ) : ℕ → ℕ → Bool
  | 0, p => decide (p.Prime ∧ p%6=1 ∧ p∉B)
  | d+1, p => decide (p.Prime ∧ p%6=1 ∧ p∉B) &&
      (p+1).primeFactorsList.all (fun q => decide (q=2 ∨ q∈B ∨ cut≤q) || admissible B cut d q)

theorem admissible_complete {X E B : Finset ℕ} (G : ExceptionalGraph X E)
    (disjoint : Disjoint X B) (res : ∀p∈X,p%6=1)
    (cut : ℕ) (fixed : ∀q∈E,q<cut → q∈B) (d : ℕ) :
    ∀p∈X,admissible B cut d p=true := by
  induction d with
  | zero =>
    intro p pm
    exact decide_eq_true ⟨(G.pr p pm).1,res p pm,fun m => Finset.disjoint_left.mp disjoint pm m⟩
  | succ d ih =>
    intro p pm
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨(G.pr p pm).1,res p pm,fun m => Finset.disjoint_left.mp disjoint pm m⟩,?_⟩
    intro q qm
    by_cases easy : q=2 ∨ q∈B ∨ cut≤q
    · simp [easy]
    simp only [decide_eq_false easy,Bool.false_or]
    have q2 : q≠2 := fun e => easy (Or.inl e)
    have qe : q∉E := fun m => easy (Or.inr (Or.inl (fixed q m (by by_contra! bad;exact easy (Or.inr (Or.inr bad))))))
    have primeInfo:=Nat.mem_primeFactorsList'.mp qm
    exact ih q (G.closed q primeInfo.1 q2 qe p pm primeInfo.2.1)

/-- A cap at a possible simple child includes its own factor and every
admissible higher continuation. Injection of suppliers charges all simple
components to source vertices, even at branching nodes. -/
theorem cap_product {X E : Finset ℕ} (G : ExceptionalGraph X E)
    (β : ℕ → ℝ) (base : ∀p∈X,1+1/(p:ℝ)≤β p)
    (step : ∀p∈X,∀q∈X,q∣p+1 → (1+1/(q:ℝ))*β p≤β q) :
    (∏p∈X,(1+1/(p:ℝ))) ≤ ∏p∈basal X,β p := by
  let c (p : ℕ) := 1+1/(p:ℝ)
  have pos (p : ℕ) : 0<c p := by dsimp [c];positivity
  have bp (p : ℕ) (m : p∈X) : 0<β p := (pos p).trans_le (base p m)
  have le:=general_leaf_budget G (fun p => Real.log (c p)) (fun p => Real.log (β p)-Real.log (c p)) (by
    intro p pm
    exact sub_nonneg.mpr (Real.log_le_log (pos p) (base p pm))) (by
    intro p pm q qm div
    have h:=Real.log_le_log (mul_pos (pos q) (bp p pm)) (step p pm q qm div)
    change Real.log (c q*β p)≤_ at h
    rw [Real.log_mul (pos q).ne' (bp p pm).ne'] at h
    linarith)
  have eq : (∑p∈basal X,(Real.log (c p)+(Real.log (β p)-Real.log (c p))))=∑p∈basal X,Real.log (β p) := by
    apply sum_congr rfl;intro p _;ring
  rw [eq,←Real.log_prod (fun p _ => (pos p).ne'),←Real.log_prod (s:=basal X)
    (fun p m => (bp p (mem_filter.mp m).1).ne')] at le
  exact (Real.log_le_log_iff (prod_pos (fun p _ => pos p))
    (prod_pos (fun p m => bp p (mem_filter.mp m).1))).mp le

theorem source_capacity {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (z2 : z≠2)
    {L : Finset ℕ} (leaf : L⊆simple n) : (∑p∈L,(p+1).factorization z)≤n.factorization z := by
  let cost (p : ℕ) := (1+p^n.factorization p).factorization z
  have incl : L⊆n.primeFactors := fun p m => (mem_erase.mp (mem_filter.mp (leaf m)).1).2
  calc
    _ = ∑p∈L,cost p := sum_congr rfl (fun p pm => by
      dsimp [cost];rw [(mem_filter.mp (leaf pm)).2,pow_one,add_comm])
    _ ≤ ∑p∈n.primeFactors,cost p := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
    _ = n.factorization z := by
      dsimp [cost]
      rw [←Nat.factorization_prod_apply (fun p _ => by positivity),
        OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
        Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
        Finsupp.single_apply,if_neg (Ne.symm z2),zero_add]

/-- Integral knapsack for an upper bound on real path products. The input
list may be any set of possible leaves, with each element supplied once. -/
noncomputable def capacityBound {α : Type*} (w : α→ℕ) (β : α→ℝ) : List α → ℕ → ℝ
  | [], _ => 1
  | a::t, e => if w a≤e then max (capacityBound w β t e) (β a*capacityBound w β t (e-w a))
              else capacityBound w β t e

theorem capacity_complete {α : Type*} [DecidableEq α] (w : α→ℕ) (β : α→ℝ)
    (nonneg : ∀a,0≤β a) (t : List α) (L : Finset α) (e : ℕ)
    (incl : ∀a∈L,a∈t) (cost : (∑a∈L,w a)≤e) :
    (∏a∈L,β a)≤capacityBound w β t e := by
  induction t generalizing L e with
  | nil =>
    have empty : L=∅ := eq_empty_iff_forall_notMem.mpr (fun a m => by simpa using incl a m)
    simp [empty,capacityBound]
  | cons a t ih =>
    by_cases chosen : a∈L
    · have wa : w a≤e := (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) chosen).trans cost
      have cut : (∑x∈L.erase a,w x)≤e-w a := by
        have eq:=sum_erase_add (f:=w) L chosen
        omega
      have rest (x : α) (m : x∈L.erase a) : x∈t :=
        (List.mem_cons.mp (incl x (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
      rw [capacityBound,if_pos wa,←prod_erase_mul (f:=β) L chosen,mul_comm]
      exact (mul_le_mul_of_nonneg_left (ih _ _ rest cut) (nonneg a)).trans (le_max_right ..)
    · have rest (x : α) (m : x∈L) : x∈t :=
        (List.mem_cons.mp (incl x m)).resolve_left (fun eq => chosen (eq ▸ m))
      have le:=ih _ _ rest cost
      unfold capacityBound
      split
      · exact le.trans (le_max_left ..)
      · exact le

end CurioSAI.NoThree
#print axioms CurioSAI.NoThree.simple_base_graph
#print axioms CurioSAI.NoThree.leaf_smooth
#print axioms CurioSAI.NoThree.admissible_complete
#print axioms CurioSAI.NoThree.cap_product
#print axioms CurioSAI.NoThree.source_capacity
#print axioms CurioSAI.NoThree.capacity_complete
