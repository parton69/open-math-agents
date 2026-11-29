import OMAReductions.R_Erdos1052_erdos_1052_R1


/-!
# Finiteness of unitary-perfect numbers with boundedly many components outside one prime path

This file uses the fixed-cardinality theorem of Subbarao and Warren as
formalized in the registered first reduction of Erdős 1052 by @adammcarter.
The one-path extension is by CurioSAI Lab, @parton69, Codex, gpt-6.2-astra.
-/


/- A bounded positive odd remainder makes an ordinary prime successor path
reversible after adjoining the residue modulo its initial prime. -/
namespace OMA.PrimePath

private theorem odd_order {u s : ℕ} (hu : Odd u) :
    (2^s*u).factorization 2=s := by
  have d : ¬2∣u := by
    obtain ⟨v,hv⟩:=hu
    omega
  have u0 : u ≠ 0 := fun h => d (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) u0,Finsupp.add_apply,Nat.prime_two.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd d]
  simp

private theorem undo {d s p : ℕ→ℕ} {B r : ℕ} [Fact (p 0).Prime]
    (odd : ∀i ≤ r,Odd (d i)) (p2 : p 0 ≠ 2)
    (power : ∀i < r,p (i+1)+1=2^(s i)*p i)
    (lhs : ∀i < r,d (i+1)+B=2^(s i)*d i)
    {i j : ℕ} (hi : i < r) (hj : j < r)
    (hd : d (i+1)=d (j+1))
    (hm : (p (i+1):ZMod (p 0))=p (j+1)) :
    d i=d j ∧ (p i:ZMod (p 0))=p j := by
  have de : 2^(s i)*d i=2^(s j)*d j := by rw [←lhs i hi,hd,lhs j hj]
  have se := congrArg (fun n : ℕ => n.factorization 2) de
  rw [odd_order (odd i hi.le),odd_order (odd j hj.le)] at se
  rw [se] at de
  have two : (2:ZMod (p 0)) ≠ 0 := by
    have hn : ¬p 0∣2 := fun h => p2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out : (p 0).Prime).ne_one)
    simpa only [Nat.cast_two] using mt (ZMod.natCast_eq_zero_iff 2 (p 0)).mp hn
  have pl := congrArg (Nat.cast : ℕ → ZMod (p 0)) (power i hi)
  have pr := congrArg (Nat.cast : ℕ → ZMod (p 0)) (power j hj)
  push_cast at pl pr
  rw [se,hm] at pl
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) de,
    mul_left_cancel₀ (pow_ne_zero _ two) (pl.symm.trans pr)⟩

theorem state_bound {p s d : ℕ→ℕ} {B M r : ℕ}
    (prime : ∀i ≤ r,(p i).Prime) (p2 : p 0 ≠ 2) (distinct : ∀i,0 < i → i ≤ r → p 0 ≠ p i)
    (odd : ∀i ≤ r,Odd (d i)) (bound : ∀i ≤ r,d i ≤ M)
    (power : ∀i < r,p (i+1)+1=2^(s i)*p i)
    (lhs : ∀i < r,d (i+1)+B=2^(s i)*d i) :
    r+1 ≤ (M+1)*p 0 := by
  classical
  let _ : Fact (p 0).Prime := ⟨prime 0 (Nat.zero_le _)⟩
  have clash (i : ℕ) : ∀ j, i < j → j ≤ r → d i=d j → (p i:ZMod (p 0))=p j → False := by
    induction i with
    | zero =>
      intro j j0 jr _ eq
      have zero : (p j : ZMod (p 0))=0 := eq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _))
      exact distinct j j0 jr ((Nat.prime_dvd_prime_iff_eq (prime 0 (by omega)) (prime j jr)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp zero))
    | succ i ih =>
      rintro (_|j) less jr dd eq
      · omega
      · obtain ⟨de,pe⟩:=undo odd p2 power lhs (i:=i) (j:=j) (by omega) (by omega) dd eq
        exact ih j (by omega) (by omega) de pe
  let state (i : ℕ) : ℕ×ZMod (p 0) := (d i,p i)
  have inj : (Finset.range (r+1) : Set ℕ).InjOn state := by
    intro i mi j mj eq
    have ir := Finset.mem_range.mp mi
    have jr := Finset.mem_range.mp mj
    have hde := congrArg Prod.fst eq
    have hpe := congrArg Prod.snd eq
    dsimp [state] at hde hpe
    rcases lt_trichotomy i j with h|h|h
    · exact (clash i j h (by omega) hde hpe).elim
    · exact h
    · exact (clash j i h (by omega) hde.symm hpe.symm).elim
  have card := Finset.card_le_card_of_injOn (s:=Finset.range (r+1))
    (t:=(Finset.range (M+1)) ×ˢ (Finset.univ : Finset (ZMod (p 0)))) state (by
      intro i mi
      have ir := Finset.mem_range.mp mi
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := bound i (by omega);dsimp [state];omega),
        Finset.mem_univ _⟩) inj
  simpa [ZMod.card] using card

end OMA.PrimePath

/- An otherwise fixed dyadic source cannot escape along a single uncharged
unary prime path, even when the individual dyadic exponents are unrestricted. -/
namespace OMA.PrimePath
open Finset

def elapsed (s : ℕ→ℕ) (i : ℕ) := ∑j∈range i,s j

end OMA.PrimePath

/- Normalization and tail estimates for finite prime paths whose successive
vertices differ by a power-of-two multiplier and subtraction of one. -/
namespace OMA.PrimePath

structure Path where
  length : ℕ
  p : ℕ→ℕ
  s : ℕ→ℕ
  prime : ∀i≤length,(p i).Prime ∧ Odd (p i)
  step : ∀i<length,0<s i
  edge : ∀i<length,p (i+1)+1=2^(s i)*p i

namespace Path

def time (w : Path) (i : ℕ) : ℕ := elapsed w.s i

@[simp] theorem time_zero (w : Path) : w.time 0=0 := by simp [time,elapsed]

theorem time_succ (w : Path) (i : ℕ) : w.time (i+1)=w.time i+w.s i := Finset.sum_range_succ ..

noncomputable def norm (w : Path) : ℝ := (w.p w.length:ℝ)/2^(w.time w.length)

noncomputable def weight (w : Path) : ℝ := (w.p 0:ℝ)/w.norm

theorem norm_pos (w : Path) : 0<w.norm := div_pos
  (by exact_mod_cast (w.prime _ le_rfl).1.pos) (by positivity)

theorem two (w : Path) (i : ℕ) (hi : i<w.length) : 2≤2^(w.s i) := by
  calc 2=2^1 := rfl
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (w.step i hi)

theorem growth (w : Path) (i : ℕ) (hi : i<w.length) : w.p i<w.p (i+1) := by
  have h:=w.edge i hi
  have lo:=(w.prime i hi.le).1.two_le
  nlinarith only [Nat.mul_le_mul_right (w.p i) (w.two i hi),h,lo]

theorem distinct_start (w : Path) (i : ℕ) : 0 < i → i≤w.length → w.p 0≠w.p i := by
  induction i with
  | zero => omega
  | succ i ih =>
    intro _ hi
    have grow (j : ℕ) (h : j≤w.length) : w.p 0≤w.p j := by
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (by omega)).trans (w.growth j (by omega)).le
    exact ((grow i (by omega)).trans_lt (w.growth i (by omega))).ne

noncomputable def tail (w : Path) (i : ℕ) : ℝ := w.p i-2^(w.time i)*w.norm

@[simp] theorem tail_last (w : Path) : w.tail w.length=0 := by
  dsimp [tail,norm];field_simp;ring

theorem tail_step (w : Path) (i : ℕ) (hi : i<w.length) :
    (2:ℝ)^(w.s i)*w.tail i=w.tail (i+1)+1 := by
  have h:=congrArg (Nat.cast : ℕ→ℝ) (w.edge i hi)
  push_cast at h
  dsimp [tail];rw [w.time_succ,pow_add]
  linear_combination -h

theorem tail_bounds (w : Path) (i : ℕ) (hi : i≤w.length) : 0≤w.tail i ∧ w.tail i≤1 := by
  refine Nat.decreasingInduction (motive:=fun j _ => 0≤w.tail j ∧ w.tail j≤1) ?_ ?_ hi
  · intro j hj ih
    have h:=w.tail_step j hj
    have t : (2:ℝ)≤2^(w.s j) := by exact_mod_cast w.two j hj
    have p : (0:ℝ)<2^(w.s j) := by positivity
    exact ⟨nonneg_of_mul_nonneg_right (h ▸ (by linarith : 0≤w.tail (j+1)+1)) p,
      by by_contra! bad;nlinarith only [mul_le_mul_of_nonneg_right t (by linarith : 0≤w.tail j),ih.2,h,bad]⟩
  · simp

theorem weight_bounds (w : Path) : 1≤w.weight ∧ w.weight≤1+1/((w.p 0:ℝ)-1) := by
  have t:=w.tail_bounds 0 (Nat.zero_le _)
  dsimp only [tail] at t
  rw [time_zero,pow_zero,one_mul] at t
  have n:=w.norm_pos
  have p : (2:ℝ)≤w.p 0 := by exact_mod_cast (w.prime 0 (Nat.zero_le _)).1.two_le
  unfold weight
  constructor
  · apply (le_div_iff₀ n).mpr;linarith [t.1]
  · have p1 : 0 < (w.p 0:ℝ)-1 := by linarith
    calc
      _ ≤ (w.p 0:ℝ)/((w.p 0:ℝ)-1) := div_le_div_of_nonneg_left (by positivity) p1 (by linarith [t.2])
      _ = _ := by field_simp [p1.ne'];ring

end Path
end OMA.PrimePath

/- Explicit isolation of every even-over-odd rational in the possible
normalized endpoints of all finite unitary prime paths with fixed start. -/
namespace OMA.PrimePath
namespace Path

def horizon (B q : ℕ) := (4*B)*((B+1)*q)

private theorem nat_pow_le {x u : ℕ} (h : x≤u) : (2:ℝ)^x≤2^u := pow_le_pow_right₀ (by norm_num) h

theorem norm_gap (w : Path) {A B : ℕ} (ha : Even A) (hb : Odd B) :
    1/((2:ℝ)*2^(horizon B (w.p 0))) ≤ |(B:ℝ)*w.norm-A| := by
  by_contra! near
  let K := (B+1)*w.p 0
  let H := horizon B (w.p 0)
  let er : ℝ := (B:ℝ)*w.norm-A
  let D (i : ℕ) : ℤ := (B:ℤ)*w.p i-(A:ℤ)*2^(w.time i)
  have bsign : 0<B := by obtain ⟨v,hv⟩:=hb;omega
  have oddD (i : ℕ) (hi : i≤w.length) : Odd (D i) := by
    obtain ⟨v,hv⟩:= hb.mul (w.prime i hi).2
    obtain ⟨a,aa⟩:= ha
    have hw : (B:ℤ)*w.p i=2*(v:ℤ)+1 := by exact_mod_cast hv
    have ha' : (A:ℤ)=(a:ℤ)+a := by exact_mod_cast aa
    refine ⟨(v:ℤ)-a*2^(w.time i),?_⟩
    dsimp [D];rw [hw,ha'];ring
  have diff (i : ℕ) : (D i:ℝ)=(B:ℝ)*w.tail i+2^(w.time i)*er := by
    dsimp [D,tail,er];push_cast;ring
  have tiny (i : ℕ) (hi : w.time i≤H) : |(2:ℝ)^(w.time i)*er|<1/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^(w.time i))]
    have ne : |er|<1/((2:ℝ)*2^H) := near
    have ppos : (0:ℝ)<2*2^H := by positivity
    have m:=(lt_div_iff₀ ppos).mp ne
    nlinarith only [mul_le_mul_of_nonneg_right (nat_pow_le hi) (abs_nonneg er),m]
  have rangeD (i : ℕ) (hi : i≤w.length) (ht : w.time i≤H) : 1≤D i ∧ D i≤B := by
    have h := abs_lt.mp (tiny i ht)
    have t := w.tail_bounds i hi
    have r := diff i
    have neg : (-1:ℝ)<D i := by nlinarith only [r,h.1,mul_nonneg (Nat.cast_nonneg B) t.1]
    have pos : (D i:ℝ)<(B:ℝ)+1 := by
      nlinarith only [r,h.2,mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg B : (0:ℝ)≤B)]
    have lo : (-1:ℤ)<D i := by exact_mod_cast neg
    have hi' : D i<(B:ℤ)+1 := by exact_mod_cast pos
    obtain ⟨v,hv⟩:=oddD i hi
    omega
  have small_step (i : ℕ) (hi : i<w.length) (ht : w.time i≤H) : w.s i≤4*B := by
    have rd:=rangeD i hi.le ht
    have low : (1:ℝ)≤D i := by exact_mod_cast rd.1
    have t:=abs_lt.mp (tiny i ht)
    have δ : (1:ℝ)/2<(B:ℝ)*w.tail i := by linarith [diff i,t.2]
    have cap : (2:ℝ)^(w.s i)*w.tail i≤2 := by rw [w.tail_step i hi];linarith [(w.tail_bounds (i+1) (by omega)).2]
    have r : (2:ℝ)^(w.s i)≤4*B := by
      nlinarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg B : (0:ℝ)≤B),
        mul_le_mul_of_nonneg_left δ.le (show (0:ℝ)≤2^(w.s i) by positivity)]
    have np : 2^(w.s i)≤4*B := by exact_mod_cast r
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans np
  have times (i : ℕ) : i≤w.length → i≤K → w.time i≤(4*B)*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro len cap
      have ti:=ih (by omega) (by omega)
      have small : w.time i≤H := ti.trans (Nat.mul_le_mul_left _ (by omega : i≤K))
      rw [w.time_succ,Nat.mul_succ]
      exact Nat.add_le_add ti (small_step i (by omega) small)
  have all (i : ℕ) (l : i≤w.length) (k : i≤K) : w.time i≤H :=
    (times i l k).trans (Nat.mul_le_mul_left _ k)
  have len : w.length<K := by
    by_contra! bad
    let d (i : ℕ) := (D i).toNat
    have dn (i : ℕ) (hi : i≤K) : (d i:ℤ)=D i := Int.toNat_of_nonneg
      (by have := (rangeD i (hi.trans bad) (all i (hi.trans bad) hi)).1;omega)
    have od (i : ℕ) (hi : i≤K) : Odd (d i) := by
      have := oddD i (hi.trans bad)
      rw [←dn i hi] at this
      exact_mod_cast this
    have bound (i : ℕ) (hi : i≤K) : d i≤B := by
      have h:= (rangeD i (hi.trans bad) (all i (hi.trans bad) hi)).2
      rw [←dn i hi] at h
      exact_mod_cast h
    have step (i : ℕ) (hi : i<K) : d (i+1)+B=2^(w.s i)*d i := by
      zify
      rw [dn (i+1) (by omega),dn i hi.le]
      have h := congrArg (Nat.cast : ℕ→ℤ) (w.edge i (by omega))
      push_cast at h
      dsimp [D];rw [w.time_succ,pow_add]
      linear_combination (B:ℤ)*h
    have p2 : w.p 0≠2 := by obtain ⟨v,hv⟩:=(w.prime 0 (by omega)).2;omega
    have fin:=state_bound (fun i h => (w.prime i (h.trans bad)).1) p2
      (fun i hi h => w.distinct_start i hi (h.trans bad)) od bound
      (fun i hi => w.edge i (hi.trans_le bad)) step
    dsimp [K] at fin
    omega
  have good := all w.length le_rfl len.le
  have lo:= (rangeD w.length le_rfl good).1
  have real : (1:ℝ)≤D w.length := by exact_mod_cast lo
  rw [diff w.length,w.tail_last,mul_zero,zero_add] at real
  linarith [(abs_lt.mp (tiny w.length good)).2]

end Path
end OMA.PrimePath

/- No rational number with odd numerator and even denominator belongs to
the closure of abundancy factors contributed by a single ordinary prime path,
even after multiplication by boundedly many off-path odd-prime factors. -/
namespace OMA.PrimePath
open Filter Topology
open scoped Pointwise

def pathMasses : Set ℝ := closure (Set.range Path.weight)

theorem compact_pathMasses : IsCompact pathMasses := by
  apply isCompact_Icc.of_isClosed_subset isClosed_closure (s:=Set.Icc (1:ℝ) 2)
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨w,rfl⟩
  have h:=(w.prime 0 (Nat.zero_le _)).1.two_le
  have lower : 1≤(w.p 0:ℝ)-1 := by
    have h2 : (2:ℝ)≤w.p 0 := by exact_mod_cast h
    linarith
  have inv:=(div_le_one (by linarith : 0<(w.p 0:ℝ)-1)).mpr lower
  exact ⟨w.weight_bounds.1,by linarith [w.weight_bounds.2]⟩

theorem odds_excluded {N D : ℕ} (hN : Odd N) (hD : Even D) (Dpos : 0<D) :
    (N:ℝ)/D ∉ pathMasses := by
  have dpos : (0:ℝ)<D := by exact_mod_cast Dpos
  by_cases order : N<D
  · have sub : pathMasses⊆Set.Ici (1:ℝ) := closure_minimal (by rintro _ ⟨w,rfl⟩;exact w.weight_bounds.1) isClosed_Ici
    intro h
    have hn : (N:ℝ)<D := by exact_mod_cast order
    exact (not_lt_of_ge (sub h)) ((div_lt_one dpos).mpr hn)
  have nd : D+1≤N := by obtain ⟨u,hu⟩:=hN;obtain ⟨v,hv⟩:=hD;omega
  let C:=D+2
  let T:ℝ:=1+1/(D+1:ℝ)
  let E:ℝ:=1/(2*2^(Path.horizon N C))
  have cl : pathMasses⊆Set.Iic T ∪ {x : ℝ | E≤C*|(N:ℝ)-D*x|} := by
    apply closure_minimal _ (isClosed_Iic.union (isClosed_le continuous_const
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)).abs)))
    rintro _ ⟨w,rfl⟩
    by_cases large : C≤w.p 0
    · left
      have hp : (D:ℝ)+1≤(w.p 0:ℝ)-1 := by
        have := (show (D:ℝ)+2≤w.p 0 by exact_mod_cast large)
        linarith
      exact w.weight_bounds.2.trans (by dsimp [T];gcongr)
    · right
      have hq : w.p 0≤C := by omega
      have hor : Path.horizon N (w.p 0)≤Path.horizon N C :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
      have ε : E ≤ 1/((2:ℝ)*2^(Path.horizon N (w.p 0))) := by
        dsimp [E]
        gcongr; norm_num
      have gap:=w.norm_gap (hD.mul_right (w.p 0)) hN
      have gw:=gap.trans (le_mul_of_one_le_right (abs_nonneg _) w.weight_bounds.1)
      have pos:=w.norm_pos
      have id : ((N:ℝ)*w.norm-(D*w.p 0:ℕ))*w.weight = (w.p 0:ℝ)*(N-D*w.weight) := by
        unfold Path.weight;push_cast;field_simp
      rw [←abs_of_nonneg (zero_le_one.trans w.weight_bounds.1),←abs_mul,id,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)] at gw
      change E≤(C:ℝ)*|(N:ℝ)-D*w.weight|
      exact (ε.trans gw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (w.p 0:ℝ)≤(C:ℝ)) (abs_nonneg _))
  intro inside
  rcases cl inside with far|gap
  · change (N:ℝ)/D≤T at far
    have hn : (D:ℝ)+1≤N := by exact_mod_cast nd
    have hi : T<(N:ℝ)/D := by
      apply (lt_div_iff₀ dpos).mpr
      dsimp [T]
      have dp : (0:ℝ)<D+1 := by positivity
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hn dp.le]
    exact far.not_gt hi
  · change E≤(C:ℝ)*|(N:ℝ)-D*(N/D)| at gap
    rw [mul_div_cancel₀ _ dpos.ne',sub_self,abs_zero,mul_zero] at gap
    exact (by dsimp [E];positivity : 0<E).not_ge gap

end OMA.PrimePath

/- An arbitrary odd-prime source has bounded dyadic exponent whenever the
number of primes outside one ordinary successor path is bounded. -/
namespace OMA.PrimePath
open Finset Filter Topology
open scoped Pointwise

noncomputable def abundance (P : Finset ℕ) : ℝ := ∏p∈P,(1+(p:ℝ)⁻¹)

namespace Path

def vertices (w : Path) : Finset ℕ := (range (w.length+1)).image w.p
def upperVertices (w : Path) : Finset ℕ := (range w.length).image (fun i => w.p (i+1))

theorem vertex_prime (w : Path) {p : ℕ} (hp : p∈w.vertices) : p.Prime ∧ Odd p := by
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
  exact w.prime i (by have := mem_range.mp hi;omega)

theorem start_mem (w : Path) : w.p 0∈w.vertices := mem_image.mpr ⟨0,by simp,rfl⟩

theorem vertices_eq (w : Path) : w.vertices=insert (w.p 0) w.upperVertices := by
  ext q
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    cases i with
    | zero => simp
    | succ i => exact mem_insert_of_mem (mem_image.mpr ⟨i,by simpa using hi,rfl⟩)
  · intro h
    rcases mem_insert.mp h with rfl|m
    · exact w.start_mem
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
      exact mem_image.mpr ⟨i+1,by simpa using hi,rfl⟩

theorem increase_on (w : Path) {i j : ℕ} (hi : i<j) (hj : j≤w.length) : w.p i<w.p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have inc:=w.growth j (by omega)
    by_cases h : i=j
    · exact h ▸ inc
    · exact (ih (by omega) (by omega)).trans inc

theorem upper_abundance (w : Path) : abundance w.upperVertices=w.weight := by
  let f (i : ℕ) := w.p (i+1)
  have hinj : Set.InjOn f (range w.length) := by
    intro i hi j hj eq
    have ci:=mem_range.mp hi
    have cj:=mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((w.increase_on (by omega : i+1 < j+1) (by omega)).ne eq)
    · exact h
    · exact False.elim ((w.increase_on (by omega : j+1 < i+1) (by omega)).ne eq.symm)
  have telescope (i : ℕ) (hi : i≤w.length) :
      (∏j∈range i,(1+(w.p (j+1):ℝ)⁻¹))*(w.p i)=2^(w.time i)*(w.p 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have pre:=ih (by omega)
      have pos : (w.p (i+1):ℝ)≠0 := by exact_mod_cast (w.prime _ hi).1.ne_zero
      have h:=congrArg (Nat.cast : ℕ→ℝ) (w.edge i (by omega))
      push_cast at h
      rw [prod_range_succ,w.time_succ,pow_add]
      calc
        _ = (∏j∈range i,(1+(w.p (j+1):ℝ)⁻¹))*((w.p (i+1):ℝ)+1) := by field_simp
        _ = _ := by rw [h];linear_combination (2:ℝ)^(w.s i)*pre
  change (∏p∈(range w.length).image f,(1+(p:ℝ)⁻¹))=_
  rw [prod_image hinj]
  unfold weight norm
  field_simp
  apply (eq_div_iff (by exact_mod_cast (w.prime w.length le_rfl).1.ne_zero)).mpr
  simpa [f,one_div,mul_comm] using telescope w.length le_rfl

end Path

end OMA.PrimePath

/- Removing the first prime separates a single ordinary abundancy factor.
The whole remaining path has mass uniformly near one when that first prime
is large. -/
namespace OMA.PrimePath.Path
open Finset

def drop (w : Path) (hr : 0 < w.length) : Path where
  length := w.length-1
  p := fun i => w.p (i+1)
  s := fun i => w.s (i+1)
  prime := fun i h => w.prime _ (by omega)
  step := fun i h => w.step _ (by omega)
  edge := fun i h => w.edge _ (by omega)

theorem upper_drop {w : Path} (hr : 0 < w.length) :
    w.upperVertices=insert (w.p 1) (w.drop hr).upperVertices := by
  ext q
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    cases i with
    | zero => simp
    | succ i =>
      refine mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩)
      have := mem_range.mp hi
      change i<w.length-1
      omega
  · intro h
    rcases mem_insert.mp h with rfl|m
    · exact mem_image.mpr ⟨0,mem_range.mpr hr,rfl⟩
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
      have t:=mem_range.mp hi
      change i<w.length-1 at t
      exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩

theorem weight_drop {w : Path} (hr : 0 < w.length) :
    w.weight=(1+(w.p 1:ℝ)⁻¹)*(w.drop hr).weight := by
  have no : w.p 1∉(w.drop hr).upperVertices := by
    rintro h
    obtain ⟨i,hi,eq⟩:=mem_image.mp h
    have t:=mem_range.mp hi
    change i<w.length-1 at t
    exact (w.increase_on (by omega : 1 < i+1+1) (by omega)).ne eq.symm
  rw [←w.upper_abundance,upper_drop hr,←(w.drop hr).upper_abundance]
  exact Finset.prod_insert no

theorem weight_le_first {w : Path} (hr : 0 < w.length) :
    w.weight≤1+2/((w.p 1:ℝ)-1) := by
  have p : (2:ℝ)≤w.p 1 := by exact_mod_cast (w.prime _ hr).1.two_le
  have b:=(w.drop hr).weight_bounds.2
  change (w.drop hr).weight≤1+1/((w.p 1:ℝ)-1) at b
  rw [weight_drop hr]
  calc
    _ ≤ (1+(w.p 1:ℝ)⁻¹)*(1+1/((w.p 1:ℝ)-1)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by field_simp [show (w.p 1:ℝ)≠0 by linarith,show (w.p 1:ℝ)-1≠0 by linarith];ring

theorem weight_empty {w : Path} (h : w.length=0) : w.weight=1 := by
  rw [←w.upper_abundance]
  simp [upperVertices,h,abundance]

end OMA.PrimePath.Path

/- Every positive rational target has an interval immediately below it
containing no ordinary prime-path mass. Peeling a bounded first prime lowers
the two-adic valuation of the target until odd-over-even isolation applies. -/
namespace OMA.PrimePath
open Finset Filter Topology

def BelowGap (S : Set ℝ) (R : ℝ) : Prop := ∃ ε : ℝ, 0<ε ∧ ∀x∈S,x<R → x≤R-ε

theorem common_gap {ι : Type*} (I : Finset ι) {δ : ι→ℝ} (pos : ∀i∈I,0<δ i) :
    ∃ε : ℝ,0<ε ∧ ∀i∈I,ε≤δ i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a S ha ih =>
    obtain ⟨u,up,ub⟩:=ih (fun i h => pos i (mem_insert_of_mem h))
    refine ⟨min u (δ a),lt_min up (pos a (by simp)),?_⟩
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ub i h)

theorem BelowGap.of_not_mem_closure {S : Set ℝ} {R : ℝ} (h : R∉closure S) : BelowGap S R := by
  obtain ⟨ε,ep,sub⟩:=Metric.isOpen_iff.mp (isClosed_closure (s:=S)).isOpen_compl R h
  refine ⟨ε,ep,fun x xs below => ?_⟩
  by_contra! close
  have inball : x∈Metric.ball R ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith)];linarith
  exact (sub inball) (subset_closure xs)

private theorem path_step {R : ℝ} (next : ∀p : ℕ,p.Prime → Odd p →
    BelowGap (Set.range Path.weight) (R/(1+(p:ℝ)⁻¹))) : BelowGap (Set.range Path.weight) R := by
  by_cases hi : 1<R
  · obtain ⟨C,large⟩:=exists_nat_gt (1+4/(R-1))
    let small:=(range C).filter (fun p => p.Prime ∧ Odd p)
    have pick (p : ℕ) : ∃ε : ℝ, 0<ε ∧ (p∈small → ∀y∈Set.range Path.weight,
        y<R/(1+(p:ℝ)⁻¹) → y≤R/(1+(p:ℝ)⁻¹)-ε) := by
      by_cases m : p∈small
      · obtain ⟨ε,pos,h⟩:=next p (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
        exact ⟨ε,pos,fun _ => h⟩
      · exact ⟨1,by norm_num,fun h => (m h).elim⟩
    choose δ hδ hb using pick
    obtain ⟨ε,pos,unif⟩:=common_gap small (fun p _ => hδ p)
    let gap:=min ((R-1)/2) ε
    refine ⟨gap,lt_min (by linarith) pos,?_⟩
    rintro x ⟨w,rfl⟩ lt
    have first : gap≤(R-1)/2 := min_le_left _ _
    by_cases empty : w.length=0
    · rw [Path.weight_empty empty];linarith
    have hr : 0<w.length := Nat.pos_of_ne_zero empty
    let q:=w.p 1
    by_cases big : C≤q
    · have qbig : 1+4/(R-1)<(q:ℝ) := large.trans_le (by exact_mod_cast big)
      have rp : 0<R-1 := by linarith
      have qp : (0:ℝ)<q-1 := by have := (div_pos (by norm_num : (0:ℝ)<4) rp);linarith
      have cut : 2/((q:ℝ)-1)≤(R-1)/2 := by
        apply (div_le_iff₀ qp).mpr
        have mul:= (div_lt_iff₀ rp).mp (by linarith : 4/(R-1)<q-1)
        linarith
      have lim := w.weight_le_first hr
      change w.weight≤1+2/((q:ℝ)-1) at lim
      linarith
    · have qs : q∈small := mem_filter.mpr ⟨mem_range.mpr (by omega),w.prime 1 hr⟩
      let A:ℝ:=1+(q:ℝ)⁻¹
      have a1 : 1≤A := by dsimp [A];simp
      have a0 : 0<A := zero_lt_one.trans_le a1
      have split : w.weight=A*(w.drop hr).weight:=w.weight_drop hr
      have yl : (w.drop hr).weight<R/A := (lt_div_iff₀ a0).mpr (by rw [mul_comm,←split];exact lt)
      have yb:=hb q qs _ ⟨w.drop hr,rfl⟩ yl
      change (w.drop hr).weight≤R/A-δ q at yb
      have minus:=mul_le_mul_of_nonneg_left yb a0.le
      rw [mul_sub,mul_div_cancel₀ _ a0.ne',←split] at minus
      have gm : gap≤δ q := (min_le_right _ _).trans (unif q qs)
      have scale : δ q≤A*δ q := le_mul_of_one_le_left (hδ q).le a1
      linarith
  · refine ⟨1,by norm_num,?_⟩
    rintro _ ⟨w,rfl⟩ below
    linarith [w.weight_bounds.1]

theorem path_rational_gap (N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
    BelowGap (Set.range Path.weight) ((N:ℝ)/D) := by
  have step (k : ℕ) : ∀u D : ℕ,Odd u → 0<D →
      BelowGap (Set.range Path.weight) (((2^k*u:ℕ):ℝ)/D) := by
    induction k with
    | zero =>
      intro u D odd pos
      simp only [pow_zero,one_mul]
      apply path_step
      intro p prim podd
      have hD : Even (D*(p+1)) := (podd.add_one).mul_left D
      have no:=odds_excluded (odd.mul podd) hD (Nat.mul_pos pos (Nat.succ_pos p))
      have eq : (u:ℝ)/D/(1+(p:ℝ)⁻¹)=((u*p:ℕ):ℝ)/((D*(p+1):ℕ):ℝ) := by
        have p0 : (p:ℝ)≠0 := by exact_mod_cast prim.ne_zero
        push_cast;field_simp
      rw [eq];exact BelowGap.of_not_mem_closure no
    | succ k ih =>
      intro u D odd pos
      apply path_step
      intro p prim podd
      obtain ⟨v,pv⟩:=podd
      have new:=ih (u*p) (D*(v+1)) (odd.mul ⟨v,pv⟩) (Nat.mul_pos pos (Nat.succ_pos v))
      have eq : (((2^(k+1)*u:ℕ):ℝ)/D)/(1+(p:ℝ)⁻¹)=((2^k*(u*p):ℕ):ℝ)/((D*(v+1):ℕ):ℝ) := by
        have p0 : (p:ℝ)≠0 := by exact_mod_cast prim.ne_zero
        have e : (p:ℝ)+1=2*(v+1:ℝ) := by exact_mod_cast (show p+1=2*(v+1) by omega)
        push_cast;field_simp;rw [e,pow_succ];ring
      rw [eq];exact new
  obtain ⟨k,u,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd n0.ne'
  exact eq ▸ step k u D odd d0

end OMA.PrimePath

/- Positive rational numbers have a gap from below for prime-path weights
multiplied by boundedly many arbitrary factors (x+1)/x. -/
namespace OMA.PrimePath
open Finset Filter Topology
open scoped Pointwise

noncomputable def atomN (x : ℕ) : ℝ := 1+(x:ℝ)⁻¹

theorem atomN_one_le (x : ℕ) : 1≤atomN x := by simp [atomN]
theorem atomN_pos (x : ℕ) : 0<atomN x := zero_lt_one.trans_le (atomN_one_le x)

noncomputable def mixedMass : ℕ→Set ℝ
  | 0 => Set.range Path.weight
  | m+1 => mixedMass m * Set.range atomN

theorem mixed_ge_one {m : ℕ} {x : ℝ} (h : x∈mixedMass m) : 1≤x := by
  induction m generalizing x with
  | zero => obtain ⟨w,rfl⟩:=h;exact w.weight_bounds.1
  | succ m ih =>
    obtain ⟨y,yh,z,⟨n,rfl⟩,rfl⟩:=h
    exact one_le_mul_of_one_le_of_one_le (ih yh) (atomN_one_le n)

theorem mixed_mono {j m : ℕ} (h : j ≤ m) : mixedMass j⊆mixedMass m := by
  induction h with
  | refl => rfl
  | step h ih =>
    intro x hx
    have h1 : (1:ℝ)∈Set.range atomN := ⟨0,by simp [atomN]⟩
    simpa [mixedMass] using Set.mul_mem_mul (ih hx) h1

theorem product_mixed (w : Path) (F : Finset ℕ) : w.weight*abundance F∈mixedMass F.card := by
  induction F using Finset.induction_on with
  | empty => simp [abundance,mixedMass]
  | insert p F hp ih =>
    rw [card_insert_of_notMem hp]
    have hmem:=Set.mul_mem_mul ih (Set.mem_range_self p : atomN p∈Set.range atomN)
    simpa [mixedMass,abundance,atomN,prod_insert hp,mul_left_comm,mul_assoc,mul_comm] using hmem

theorem mixed_rational_gap (m N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
    BelowGap (mixedMass m) ((N:ℝ)/D) := by
  induction m generalizing N D with
  | zero => exact path_rational_gap N D n0 d0
  | succ m ih =>
    let R:ℝ:=(N:ℝ)/D
    have Rpos : 0<R := by dsimp [R];positivity
    obtain ⟨δ,δpos,hδ⟩:=ih N D n0 d0
    change ∀y∈mixedMass m,y<R → y≤R-δ at hδ
    obtain ⟨C,large⟩:=exists_nat_gt (2*R/δ)
    have each (p : ℕ) : BelowGap (mixedMass m) (R/atomN p) := by
      cases p with
      | zero => simpa [R,atomN] using ih N D n0 d0
      | succ n =>
        have np : ((n+1:ℕ):ℝ)≠0 := by positivity
        have eq : R/atomN (n+1)=((N*(n+1):ℕ):ℝ)/((D*(n+1+1):ℕ):ℝ) := by
          dsimp [R,atomN];push_cast at *;field_simp
        rw [eq];exact ih _ _ (by positivity) (by positivity)
    choose η ηpos bounds using each
    obtain ⟨ε,εpos,unif⟩:=common_gap (range C) (fun p _ => ηpos p)
    refine ⟨min ε (δ/2),lt_min εpos (by linarith),?_⟩
    rintro x ⟨y,yh,z,⟨p,rfl⟩,rfl⟩ lt
    change y*atomN p<R at lt
    change y*atomN p≤R-min ε (δ/2)
    have yp : 0<y := zero_lt_one.trans_le (mixed_ge_one yh)
    have yr : y<R := lt_of_le_of_lt (le_mul_of_one_le_right yp.le (atomN_one_le p)) lt
    by_cases hp : p<C
    · have hb:=bounds p y yh ((lt_div_iff₀ (atomN_pos p)).mpr lt)
      have scale:=mul_le_mul_of_nonneg_right hb (atomN_pos p).le
      rw [sub_mul,div_mul_cancel₀ _ (atomN_pos p).ne'] at scale
      have bigger:=le_mul_of_one_le_right (ηpos p).le (atomN_one_le p)
      have small: min ε (δ/2)≤η p := (min_le_left _ _).trans (unif p (mem_range.mpr hp))
      linarith
    · have lp : 2*R/δ<(p:ℝ) := large.trans_le (by exact_mod_cast (show C≤p by omega))
      have p0 : (0:ℝ)<p := (div_pos (by linarith) δpos).trans lp
      have yb:=hδ y yh yr
      have e : y/(p:ℝ)≤δ/2 := by
        apply (div_le_iff₀ p0).mpr
        linarith [(div_lt_iff₀ δpos).mp lp]
      have small : min ε (δ/2)≤δ/2 := min_le_right _ _
      dsimp [atomN];rw [mul_add,mul_one,←div_eq_mul_inv];linarith

end OMA.PrimePath

/- Finitely many positive-integer supports have a prescribed rational abundance
and boundedly many components outside one ordinary prime path. -/
namespace OMA.PrimePath
open Finset

private theorem path_exact_length {N D : ℕ} (np : 0<N) (dp : 0<D) (w : Path)
    (eq : w.weight=(N:ℝ)/D) : w.length≤N := by
  have den : (w.p w.length:ℝ)≠0 := by exact_mod_cast (w.prime _ le_rfl).1.ne_zero
  unfold Path.weight Path.norm at eq
  field_simp at eq
  have intEq : 2^(w.time w.length)*(w.p 0*D)=N*w.p w.length := by
    exact_mod_cast (by linear_combination eq : (2:ℝ)^(w.time w.length)*(w.p 0*D)=N*w.p w.length)
  have dv : 2^(w.time w.length)∣N*w.p w.length := ⟨_,intEq.symm⟩
  have canc := ((w.prime w.length le_rfl).2.coprime_two_left.pow_left _).dvd_of_dvd_mul_right dv
  have time_bound (i : ℕ) (hi : i≤w.length) : i≤w.time i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [w.time_succ];have := ih (by omega);have := w.step i (by omega);omega
  exact (time_bound _ le_rfl).trans ((Nat.lt_two_pow_self (n:=_)).le.trans (Nat.le_of_dvd np canc))

theorem rational_path_length (m N D : ℕ) (np : 0<N) (dp : 0<D) :
    ∃B : ℕ,∀ (w : Path) (F : Finset ℕ), F.card ≤ m → (∀p∈F,0<p) →
      w.weight*abundance F=(N:ℝ)/D → w.length≤B := by
  classical
  induction m generalizing N D with
  | zero =>
    refine ⟨N,fun w F card pos eq => ?_⟩
    have hF : F=∅ := Finset.card_eq_zero.mp (by omega)
    rw [hF] at eq
    exact path_exact_length np dp w (by simpa [abundance] using eq)
  | succ m ih =>
    let R:ℝ:=(N:ℝ)/D
    have rp : 0<R := by dsimp [R];positivity
    obtain ⟨δ,δp,gap⟩:=mixed_rational_gap m N D np dp
    change ∀x∈mixedMass m,x<R → x≤R-δ at gap
    obtain ⟨C,large⟩:=exists_nat_gt (R/δ)
    have each (q : ℕ) : ∃B : ℕ,∀ (w : Path) (F : Finset ℕ), F.card ≤ m → (∀p∈F,0<p) →
        w.weight*abundance F=R/atomN (q+1) → w.length≤B := by
      have nq : ((q+1:ℕ):ℝ)≠0 := by positivity
      have eq : R/atomN (q+1)=((N*(q+1):ℕ):ℝ)/((D*(q+1+1):ℕ):ℝ) := by
        dsimp [R,atomN];push_cast at *;field_simp
      rw [eq];exact ih _ _ (by positivity) (by positivity)
    choose B hB using each
    refine ⟨max N ((range C).sup B),?_⟩
    intro w F card pos eq
    rcases F.eq_empty_or_nonempty with rfl|⟨p,pp⟩
    · exact (path_exact_length np dp w (by simpa [abundance] using eq)).trans (le_max_left _ _)
    have ppos:=pos p pp
    obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ppos.ne'
    change q+1∈F at pp
    let X:=F.erase (q+1)
    have size : X.card ≤ m := by have := card_erase_add_one pp;dsimp [X];omega
    have low:=mixed_mono size (product_mixed w X)
    have part : w.weight*abundance X*atomN (q+1)=R := by
      rw [mul_assoc, mul_comm (abundance X)]
      change w.weight*((1+((q+1:ℕ):ℝ)⁻¹)*∏x∈F.erase (q+1),(1+(x:ℝ)⁻¹))=R
      rw [mul_prod_erase F (fun x : ℕ => 1+(x:ℝ)⁻¹) pp];exact eq
    have part' := (eq_div_iff (atomN_pos _).ne').mpr part
    have apos : 1<atomN (q+1) := by
      exact lt_add_of_pos_right _ (by positivity : 0<((q+1:ℕ):ℝ)⁻¹)
    have cut := gap _ low (part' ▸ div_lt_self rp apos)
    rw [part'] at cut
    have qp : (0:ℝ)<q+1 := by positivity
    have arith : R-R/atomN (q+1)=R/(q+1+1:ℝ) := by
      dsimp [atomN];push_cast;field_simp;ring
    have small : (q:ℝ)+1+1≤R/δ := by
      apply (le_div_iff₀ δp).mpr
      have h : δ≤R/(q+1+1:ℝ) := by linarith
      have h' := (le_div_iff₀ (by positivity : (0:ℝ)<q+1+1)).mp h
      linarith
    have qlt : q<C := by exact_mod_cast (show (q:ℝ)<C by linarith)
    apply (hB q w X size (fun p hp => pos p (mem_of_mem_erase hp)) part').trans
    exact (le_sup (f:=B) (mem_range.mpr qlt)).trans (le_max_right _ _)

/-- A positive rational has only finitely many supports of positive integer
denominators if all but at most m denominators form a single ordinary prime path. -/
theorem finite_rational_path_supports (m N D : ℕ) (np : 0<N) (dp : 0<D) :
    {X : Finset ℕ | (∀p∈X,0<p) ∧ abundance X=(N:ℝ)/D ∧
      ∃w : Path,w.upperVertices⊆X ∧ (X\w.upperVertices).card ≤ m}.Finite := by
  obtain ⟨B,hB⟩:=rational_path_length m N D np dp
  refine ((Set.finite_Iic (B+m)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv k ((N:ℝ)/D)).subset ?_
  rintro X ⟨pos,eq,w,sub,size⟩
  have prod : w.weight*abundance (X\w.upperVertices)=(N:ℝ)/D := by
    rw [←w.upper_abundance,mul_comm,←eq];exact prod_sdiff sub
  have len:=hB w _ size (fun p h => pos p (mem_sdiff.mp h).1) prod
  have last : w.upperVertices.card≤w.length := (card_image_le).trans (by simp)
  have card : X.card≤B+m := by have := card_sdiff_add_card_eq_card sub;omega
  exact Set.mem_iUnion₂.mpr ⟨X.card,Set.mem_Iic.mpr card,rfl,pos,eq⟩

end OMA.PrimePath

namespace OMA.PrimePath
open Finset

def Path.singleton (p : ℕ) (h : p.Prime ∧ Odd p) : Path where
  length := 0
  p := fun _ => p
  s := fun _ => 0
  prime := fun _ _ => h
  step := by omega
  edge := by omega

end OMA.PrimePath

/- A unitary-perfect integer may have an ordinary prime path of unrestricted
length. Bounding the number of prime-power components outside the path still
gives a finite set of possible integers. -/
namespace OMA.PrimePath
open Finset OMA.R_Erdos1052_erdos_1052_R1

def primePowerComponents (n : ℕ) : Finset ℕ := n.primeFactors.image (fun p => p^n.factorization p)

private theorem component_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∀q∈primePowerComponents n,0<q) ∧ abundance (primePowerComponents n)=2 ∧
      ∏q∈primePowerComponents n,q=n := by
  have n0:=h.2.ne'
  have ie : Set.InjOn (fun p => p^n.factorization p) n.primeFactors := by
    intro p hp q hq eq
    have nn {r : ℕ} (hr : r∈n.primeFactors) : n.factorization r≠0 := by
      apply Finsupp.mem_support_iff.mp;rwa [Nat.support_factorization]
    have left:=(Nat.prime_of_mem_primeFactors hp).pow_minFac (nn hp)
    have right:=(Nat.prime_of_mem_primeFactors hq).pow_minFac (nn hq)
    dsimp only at eq
    rw [eq,right] at left
    exact left.symm
  have pp : ∀q∈primePowerComponents n,0<q := by
    rintro q h
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have lhs : (∏q∈primePowerComponents n,q)=n := by
    rw [primePowerComponents,prod_image ie];exact prod_primeFactors_pow_self n0
  refine ⟨pp,?_,lhs⟩
  have right : (∏q∈primePowerComponents n,(q+1))=2*n := by
    rw [primePowerComponents,prod_image ie];simpa only [add_comm] using prod_eq_two_mul h
  have Cnum : (∏q∈primePowerComponents n,((q:ℝ)+1))=2*n := by exact_mod_cast right
  have Cden : (∏q∈primePowerComponents n,(q:ℝ))=n := by
    rw [←Nat.cast_prod,lhs]
  have fac : ∀q∈primePowerComponents n,1+(q:ℝ)⁻¹=((q:ℝ)+1)/q := by
    intro q hq
    have nz : (q:ℝ)≠0 := by exact_mod_cast (pp q hq).ne'
    field_simp
  unfold abundance
  rw [prod_congr rfl fac,prod_div_distrib,Cnum,Cden]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast n0)

/-- This strengthens fixed-cardinality finiteness by permitting an additional
ordinary prime path with unrestricted length. The omitted starting prime of the
path need not be a component of n. -/
theorem finite_unitary_one_path (m : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ ∃w : Path,w.upperVertices⊆primePowerComponents n ∧
      (primePowerComponents n\w.upperVertices).card ≤ m}.Finite := by
  refine ((finite_rational_path_supports m 2 1 (by decide) (by decide)).image
    (fun X => ∏p∈X,p)).subset ?_
  rintro n ⟨hn,w,sub,size⟩
  obtain ⟨pos,eq,prod⟩:=component_data hn
  exact ⟨primePowerComponents n,⟨pos,by simpa using eq,w,sub,size⟩,prod⟩

/-- An ordinary path is allowed to have a starting vertex outside the integer.
This lets a zero-length path witness the fixed-cardinality case. -/
theorem unitary_one_path_iff :
    {n | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃m : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → ∃w : Path,w.upperVertices⊆primePowerComponents n ∧
      (primePowerComponents n\w.upperVertices).card ≤ m := by
  classical
  constructor
  · intro hf
    let w := Path.singleton 3 ⟨by decide,by decide⟩
    refine ⟨hf.toFinset.sup (fun n => (primePowerComponents n).card),fun n hn =>
      ⟨w,by simp [w,Path.upperVertices,Path.singleton],?_⟩⟩
    simpa [w,Path.upperVertices,Path.singleton] using le_sup (f:=fun n => (primePowerComponents n).card)
      (hf.mem_toFinset.mpr hn)
  · rintro ⟨m,h⟩;exact (finite_unitary_one_path m).subset (fun n hn => ⟨hn,h n hn⟩)

end OMA.PrimePath

#print axioms OMA.PrimePath.path_rational_gap
#print axioms OMA.PrimePath.mixed_rational_gap
#print axioms OMA.PrimePath.finite_rational_path_supports
#print axioms OMA.PrimePath.finite_unitary_one_path
#print axioms OMA.PrimePath.unitary_one_path_iff
