import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
No unitary perfect number has exactly nine distinct odd prime divisors.
The proof exhausts two possible four-component prefixes and verifies finite residual equations.
All prime and arithmetic certificates are checked by the Lean kernel.
-/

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

namespace OMA.ComponentSearch

open OMA.UnitarySearch

def hintRequired (Q : ℕ) (used hints : List ℕ) :=
  hints.filter fun p => (p.Prime ∧ p ∣ Q) ∨ (p = 2 ∧ 2 ∉ used)

theorem hintRequired_subset {k lo P Q : ℕ} {used hints xs : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P) (hQ : Q ≠ 0) :
    (hintRequired Q used hints).toFinset ⊆ bases xs := by
  intro p hp
  have hs := required_subset (needsTwo := decide (2 ∉ used)) hc h.balance.symm h.powers
    (by intro hn; have hh := h.two; simp_all [bases])
  apply hs
  have hf := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
  simp only [decide_eq_true_eq] at hf
  rcases hf with ⟨hpr,hd⟩ | ⟨rfl,h2⟩
  · have hm := Nat.mem_primeFactors.mpr ⟨hpr,hd,hQ⟩
    unfold required
    split <;> simp_all
  · simp [required,h2]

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

/- Exact equations for the final one or two strictly increasing components. -/

namespace OMA.UnitaryEndpoints

theorem one_remaining {A B x : ℕ} (hAB : A < B) (h : A * (x+1) = B*x) :
    (B-A) ∣ A ∧ x = A / (B-A) := by
  have he := Nat.sub_add_cancel hAB.le
  have hx : A = (B-A)*x := by nlinarith only [congrArg (· * x) he, h]
  refine ⟨⟨x,hx⟩, ?_⟩
  conv_rhs => lhs; rw [hx]
  rw [Nat.mul_div_cancel_left _ (by omega)]

theorem two_remaining {A B x y : ℕ} (hA : 0 < A) (hAB : A < B) (hxy : x < y)
    (h : A * (x+1) * (y+1) = B*x*y) :
    ∃ d, 0 < d ∧ d ∣ A*B ∧ d*d < A*B ∧ (B-A) ∣ d+A ∧ x = (d+A)/(B-A) := by
  let C := B-A
  have hC : C+A = B := Nat.sub_add_cancel hAB.le
  have hCp : 0 < C := Nat.sub_pos_of_lt hAB
  have eqn : (C*x)*y = A*(x+y+1) := by
    nlinarith only [h, congrArg (fun v : ℕ => v*x*y) hC]
  have hx : A < C*x := by
    by_contra! hh
    have hle := Nat.mul_le_mul_right y hh
    nlinarith only [hle,eqn, Nat.zero_le (A*x),hA]
  have hCy : C*x < C*y := Nat.mul_lt_mul_of_pos_left hxy hCp
  let d := C*x-A
  let f := C*y-A
  have hd : d+A=C*x := Nat.sub_add_cancel hx.le
  have hf : f+A=C*y := Nat.sub_add_cancel (hx.trans hCy).le
  have hdf : d*f = A*B := by
    have h1 : (d+A)*(f+A) = C*(C*x*y) := by rw [hd,hf]; ring
    have h2 : C*(C*x*y) = C*(A*(x+y+1)) := congrArg (C * ·) eqn
    have h3 : C*(A*(x+y+1)) = A*(d+A)+A*(f+A)+C*A := by rw [hd,hf]; ring
    nlinarith only [h1,h2,h3,congrArg (A * ·) hC]
  have hdp : 0 < d := Nat.sub_pos_of_lt hx
  have hlt : d < f := by omega
  refine ⟨d, hdp, ⟨f,hdf.symm⟩, hdf ▸ Nat.mul_lt_mul_of_pos_left hlt hdp, ⟨x,hd⟩, ?_⟩
  change x = (d+A)/C
  rw [hd,Nat.mul_div_cancel_left _ hCp]

end OMA.UnitaryEndpoints

namespace OMA.UnitaryEndpoints

/-- The denominator of the reduced missing abundancy divides the missing product. -/
theorem reduced_denominator {P Q N D : ℕ} (h : P.Coprime Q) (balance : Q*N=P*D) : Q ∣ D := by
  apply h.symm.dvd_of_dvd_mul_left
  exact ⟨N,balance.symm⟩

/-- The successor of an optional component can only use primes of the missing
numerator or of the other missing components. -/
theorem successor_support {P Q x N D : ℕ} (balance : Q*(x+1)*N=P*x*D) :
    x+1 ∣ P*D := by
  apply (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).dvd_of_dvd_mul_left
  exact ⟨Q*N, by nlinarith only [balance]⟩

end OMA.UnitaryEndpoints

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

def nextValues (minTwo k lo P Q : ℕ) (F hints : List ℕ) : Option (List ℕ) :=
  if k = 1 then some [Q/(P-Q)]
  else if k = 2 then
    lastTwo P Q ((hints.find? (fun p => Q % p == 0 && decide p.Prime)).getD 2)
  else
    let u := endBound k lo P Q F minTwo
    if impossibleAt k u P Q F minTwo then some (candidates k lo (u-1) P F hints)
    else none

theorem nextValues_complete {minTwo k lo P Q x : ℕ} {F hints used xs values : List ℕ}
    (h : Tail k lo P Q used (x::xs)) (hf : F.Nodup)
    (hsub : F.toFinset ⊆ bases (x::xs))
    (hc : Q.Coprime P) (hQ : 0 < Q) (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints)
    (h2 : ∀ y ∈ x::xs, y.minFac = 2 → minTwo ≤ y)
    (hout : nextValues minTwo k lo P Q F hints = some values) : x ∈ values := by
  have hlt := below_target h hQ
  have hl := h.length_eq
  unfold nextValues at hout
  split at hout
  next h1 =>
    have hn : xs=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    subst xs
    have hb : Q*(x+1)=P*x := by simpa using h.balance
    have he := (OMA.UnitaryEndpoints.one_remaining hlt hb).2
    simp [← Option.some.inj hout,he]
  next =>
    split at hout
    next h2 =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        have hn : ys=[] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        subst ys
        apply lastTwo_complete hQ hlt hc.symm (h.powers _ (by simp)) (h.powers _ (by simp))
          (List.pairwise_cons.mp h.ordered |>.1 y (by simp)) _ hout
        simpa [mul_assoc] using h.balance
    next =>
      dsimp only at hout
      split at hout
      next hh =>
        rw [← Option.some.inj hout]
        apply candidates_complete h hf hsub (by omega) hp
        let u := endBound k lo P Q F minTwo
        suffices x < u by omega
        by_contra! hxu
        have hu : ∀ y ∈ x::xs, u ≤ y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | ht
          · exact hxu
          · exact hxu.trans ((List.pairwise_cons.mp h.ordered).1 y ht).le
        have := impossibleAt_false_of_tail h hc hsub hu minTwo h2
        simp [u,hh] at this
      next => simp at hout

end OMA.ComponentSearch

/- Sorted prime-power components and the equation used by the exhaustive component search. -/
namespace OMA.ComponentSearch

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_primeFactors_pow_self prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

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
  simpa using (prod_map_componentList n id).trans (prod_primeFactors_pow_self hn)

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
    simpa only [add_comm] using prod_eq_two_mul h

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
  rw [← Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul h,
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at hl
  omega

end OMA.ComponentSearch

/- Initial residual state for the exhaustive search of prime-power components. -/
namespace OMA.ComponentSearch

theorem initial_tail {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) :
    Tail (b+1) 2 2 1 [] (componentList n) := by
  let H := component_spec h hb
  exact ⟨H.increasing,H.length_eq,H.ge_two,H.primePower,H.distinctBases,H.containsTwo,
    by simpa using H.balance⟩

theorem initial_two_floor {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) {x : ℕ} (hx : x ∈ componentList n)
    (h2 : x.minFac = 2) : 2^(b-1) ≤ x := by
  obtain ⟨p,hp,rfl⟩ := mem_componentList.mp hx
  rw [component_minFac hp] at h2
  subst p
  exact Nat.pow_le_pow_right (by decide) (lower_bound_two h hb)

end OMA.ComponentSearch

namespace OMA.ComponentSearch

def nextHints (hints : List ℕ) (x : ℕ) :=
  (x.minFac :: ((x+1).primeFactorsList ++ hints)).dedup

def reject (minTwo : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, P, Q, _, _ => P != Q
  | k+1, lo, P, Q, used, hints =>
    if Q = 0 ∨ ¬ Q.Coprime P then false
    else if P ≤ Q then true
    else
      let F := (hintRequired Q used hints).dedup
      if (F.any (· ∈ used)) || (k+1 < F.length) ||
          impossibleAt (k+1) lo P Q F minTwo then true
      else match nextValues minTwo (k+1) lo P Q F hints with
        | none => false
        | some opts => opts.all fun x =>
          if lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x) then
            let P0 := P*x
            let Q0 := Q*(x+1)
            let g := P0.gcd Q0
            reject minTwo k (x+1) (P0/g) (Q0/g) (used ++ [x.minFac]) (nextHints hints x)
          else true

theorem reject_sound {minTwo k lo P Q : ℕ} {used hints xs : List ℕ}
    (h : Tail k lo P Q used xs)
    (h2 : ∀ y ∈ xs, y.minFac = 2 → minTwo ≤ y)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ hints) :
    reject minTwo k lo P Q used hints = false := by
  induction k generalizing lo P Q used hints xs with
  | zero =>
    have he := List.length_eq_zero_iff.mp h.length_eq
    subst xs
    simpa [reject] using (by simpa using h.balance : Q = P).symm
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro he; have := h.length_eq; simp_all)
    unfold reject
    split
    · rfl
    next ht =>
      push Not at ht
      have hQ : 0 < Q := Nat.pos_of_ne_zero ht.1
      have hlt := below_target h hQ
      simp only [not_le.mpr hlt, ↓reduceIte]
      let F := (hintRequired Q used hints).dedup
      have hF : F.toFinset ⊆ bases (x::ys) := by
        intro p hm
        exact hintRequired_subset (hints := hints) h ht.2 ht.1 (by simpa [F] using hm)
      have hn : F.Nodup := List.nodup_dedup _
      have hcount := required_card_le hF
      rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
      have hdis : F.any (· ∈ used) = false := by
        apply List.any_eq_false.mpr
        intro p hp
        simpa using disjoint_old hF h.distinct p (List.mem_toFinset.mpr hp)
      have himp := impossibleAt_false_of_tail h ht.2 hF h.floor minTwo h2
      change (if F.any (· ∈ used) || decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F minTwo then _ else _) = false
      simp only [hdis, Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,
        ↓reduceIte]
      split
      next => rfl
      next values hv =>
        apply Bool.eq_false_iff.mpr
        intro hall
        have hx := nextValues_complete h hn hF ht.2 hQ hp h2 hv
        have hrec := List.all_eq_true.mp hall x hx
        have ⟨hpp,hlow,hbase⟩ := next_primepow h
        have hguard : lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x) :=
          ⟨hlow,hpp,hbase,h2 x List.mem_cons_self⟩
        simp only [if_pos hguard] at hrec
        let g := (P*x).gcd (Q*(x+1))
        have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hQ (by omega))
        have hhP : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hhQ : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hs := tail_step h hg hhP hhQ
        have hnxt (r : ℕ) (hr : r.Prime) (hd : r ∣ P*x / g) : r ∈ nextHints hints x := by
          have hdiv : r ∣ P*x := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
          rcases hr.dvd_mul.mp hdiv with hd | hd
          · simp [nextHints,hp r hr hd]
          · simp [nextHints,base_of_dvd_component hr hpp hd]
        have hr := ih hs (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) hnxt
        exact Bool.noConfusion (hr.symm.trans hrec)

end OMA.ComponentSearch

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

/- Certifying prefix splits lets disjoint search subtrees be checked independently. -/
namespace OMA.ComponentSearch

def usable (minTwo lo : ℕ) (used : List ℕ) (x : ℕ) : Bool :=
  decide (lo ≤ x ∧ IsPrimePow x ∧ x.minFac ∉ used ∧ (x.minFac = 2 → minTwo ≤ x))

/-- Enumerate just the children, applying the same empty-node tests as reject. -/
def frontier (minTwo k lo P Q : ℕ) (used hints : List ℕ) : Option (List ℕ) :=
  if Q = 0 ∨ ¬ Q.Coprime P then none
  else if P ≤ Q then some []
  else
    let F := (hintRequired Q used hints).dedup
    if F.any (· ∈ used) || (k < F.length) || impossibleAt k lo P Q F minTwo then some []
    else (nextValues minTwo k lo P Q F hints).map (List.filter (usable minTwo lo used))

/-- Boolean goal for a single disjoint subtree. -/
def childReject (minTwo k P Q : ℕ) (used hints : List ℕ) (x : ℕ) : Bool :=
  let g := (P*x).gcd (Q*(x+1))
  reject minTwo k (x+1) (P*x/g) (Q*(x+1)/g) (used++[x.minFac]) (nextHints hints x)

/-- The frontier equality is independently kernel-decidable. A false-negative at
an unfinished node gives none and cannot discharge the premise. -/
theorem reject_of_split {minTwo k lo P Q : ℕ} {used hints values : List ℕ}
    (hw : frontier minTwo (k+1) lo P Q used hints = some values)
    (children : ∀ x ∈ values, childReject minTwo k P Q used hints x = true) :
    reject minTwo (k+1) lo P Q used hints = true := by
  unfold reject
  unfold frontier at hw
  split
  next h => simp [h] at hw
  next h =>
    simp only [if_neg h] at hw
    split
    next hle => rfl
    next hle =>
      simp only [if_neg hle] at hw
      dsimp only at hw ⊢
      split
      next => rfl
      next ht =>
        rw [if_neg ht] at hw
        split
        next he => simp [he] at hw
        next opts he =>
          simp only [he,Option.map_some,Option.some.injEq] at hw
          apply List.all_eq_true.mpr
          intro x hx
          split
          next hg =>
            apply children x
            rw [←hw]
            exact List.mem_filter.mpr ⟨hx,by exact decide_eq_true hg⟩
          next => rfl

/-- Check all child subtrees except the listed indices, which receive separate proofs. -/
def siblingsReject (minTwo k lo P Q : ℕ) (used hints skip : List ℕ) : Bool :=
  match frontier minTwo (k+1) lo P Q used hints with
  | none => false
  | some xs => xs.all (fun x => decide (x ∈ skip) || childReject minTwo k P Q used hints x)

/-- A compact split certificate names just the expensive sibling subtrees. -/
theorem reject_of_selected {minTwo k lo P Q : ℕ} {used hints skip : List ℕ}
    (siblings : siblingsReject minTwo k lo P Q used hints skip = true)
    (named : ∀ x ∈ skip, childReject minTwo k P Q used hints x = true) :
    reject minTwo (k+1) lo P Q used hints = true := by
  cases hw : frontier minTwo (k+1) lo P Q used hints with
  | none => simp [siblingsReject,hw] at siblings
  | some values =>
    apply reject_of_split hw
    intro x hx
    have ha : values.all (fun x => decide (x ∈ skip) || childReject minTwo k P Q used hints x) = true := by
      simpa only [siblingsReject,hw] using siblings
    by_cases hm : x ∈ skip
    · exact named x hm
    · simpa [hm] using List.all_eq_true.mp ha x hx

/-- A normalized child state can be checked without unfolding the recursive search. -/
def childState (P Q : ℕ) (used hints : List ℕ) (x : ℕ) :
    ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  let g := (P*x).gcd (Q*(x+1))
  (x+1,P*x/g,Q*(x+1)/g,used++[x.minFac],nextHints hints x)

theorem childReject_of_state {minTwo k P Q x lo' P' Q' : ℕ}
    {used hints used' hints' : List ℕ}
    (hn : childState P Q used hints x = (lo',P',Q',used',hints'))
    (hr : reject minTwo k lo' P' Q' used' hints' = true) :
    childReject minTwo k P Q used hints x = true := by
  simp only [childState,Prod.mk.injEq] at hn
  rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact hr

end OMA.ComponentSearch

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

/- Small Lucas / Pratt certificates. The list of prime factors and the Lucas witness
may come from any source. Exact factorization and all modular powers are kernel checked. -/
namespace OMA.Pratt

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => if n=0 then [] else (n%2==1) :: digits k (n/2)

def expValue : List Bool → ℕ
  | [] => 0
  | b::bs => 2*expValue bs + (if b then 1 else 0)

def residue (p a : ℕ) : List Bool → ℕ
  | [] => 1%p
  | b::bs => let r := residue p a bs
             (r*r*(if b then a else 1))%p

theorem residue_cast (p a : ℕ) (bs : List Bool) :
    (residue p a bs : ZMod p) = (a : ZMod p) ^ expValue bs := by
  induction bs with
  | nil => simp [residue,expValue,ZMod.natCast_mod]
  | cons b bs ih =>
    cases b <;> simp [residue,expValue,ZMod.natCast_mod,ih,pow_add,pow_mul',pow_two]

def checkedPow (p g n : ℕ) (one : Bool) :=
  let bs := digits (n.log2 + 1) n
  let r := residue p g bs
  (expValue bs == n) && (r < p) && ((r == 1) == one)

private theorem checked_one {p g n : ℕ} (h : checkedPow p g n true = true) :
    (g : ZMod p)^n=1 := by
  unfold checkedPow at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hn,_⟩,hr⟩ := h
  rw [←hn, ←residue_cast, hr]
  simp

private theorem checked_ne {p g n : ℕ} (hp : 1 < p) (h : checkedPow p g n false = true) :
    (g : ZMod p)^n≠1 := by
  unfold checkedPow at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨hn,hb⟩,hr⟩ := h
  intro hh
  rw [← hn, ←residue_cast] at hh
  have he := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hb, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at he
  exact hr he

def factorProduct (fs : List (ℕ × ℕ)) : ℕ := (fs.map (fun f => f.1^f.2)).prod

private theorem factor_present {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hf : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ factorProduct fs) : ∃ f ∈ fs, q=f.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    change q ∣ f.1^f.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact ⟨f, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq (hf f List.mem_cons_self)).mp
        (hq.dvd_of_dvd_pow hd)⟩
    · obtain ⟨w,hw,he⟩ := ih (fun w hw => hf _ (List.mem_cons_of_mem _ hw)) hd
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

def valid (p g : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && (factorProduct fs == p-1) && checkedPow p g (p-1) true &&
    fs.all (fun f => checkedPow p g ((p-1)/f.1) false)

theorem verify {p g : ℕ} {fs : List (ℕ × ℕ)} (hv : valid p g fs = true)
    (hf : ∀ f ∈ fs, f.1.Prime) : p.Prime := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hv
  obtain ⟨⟨⟨hp,hfac⟩,hs⟩,hn⟩ := hv
  refine lucas_primality p (g : ZMod p) (checked_one hs) ?_
  intro q hq hd
  obtain ⟨f,hf',rfl⟩ := factor_present hq hf (hfac ▸ hd)
  exact checked_ne hp (hn f hf')

end OMA.Pratt

namespace OMA.CunninghamPrimes

theorem prime_2 : Nat.Prime 2 := by decide +kernel

theorem prime_3 : Nat.Prime 3 := by decide +kernel

theorem prime_7 : Nat.Prime 7 := by decide +kernel

theorem prime_41 : Nat.Prime 41 := by decide +kernel

theorem prime_73 : Nat.Prime 73 := by decide +kernel

theorem prime_293 : Nat.Prime 293 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_73

theorem prime_3517 : Nat.Prime 3517 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_293

theorem prime_12112549 : Nat.Prime 12112549 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (7,1), (41,1), (3517,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_3517

theorem prime_83 : Nat.Prime 83 := by decide +kernel

theorem prime_13 : Nat.Prime 13 := by decide +kernel

theorem prime_1093 : Nat.Prime 1093 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

theorem prime_13063537 : Nat.Prime 13063537 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (83,1), (1093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_1093

theorem prime_67 : Nat.Prime 67 := by decide +kernel

theorem prime_197 : Nat.Prime 197 := by decide +kernel

theorem prime_15152453 : Nat.Prime 15152453 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (7,1), (41,1), (67,1), (197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_41
  · exact prime_67
  · exact prime_197

theorem prime_53 : Nat.Prime 53 := by decide +kernel

theorem prime_251 : Nat.Prime 251 := by decide +kernel

theorem prime_503 : Nat.Prime 503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_251

theorem prime_6037 : Nat.Prime 6037 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_503

theorem prime_15358129 : Nat.Prime 15358129 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (53,1), (6037,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_6037

theorem prime_5 : Nat.Prime 5 := by decide +kernel

theorem prime_241 : Nat.Prime 241 := by decide +kernel

theorem prime_15790321 : Nat.Prime 15790321 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,2), (5,1), (7,1), (13,1), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_241

theorem prime_103 : Nat.Prime 103 := by decide +kernel

theorem prime_107 : Nat.Prime 107 := by decide +kernel

theorem prime_131 : Nat.Prime 131 := by decide +kernel

theorem prime_17325013 : Nat.Prime 17325013 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (103,1), (107,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103
  · exact prime_107
  · exact prime_131

theorem prime_47 : Nat.Prime 47 := by decide +kernel

theorem prime_137 : Nat.Prime 137 := by decide +kernel

theorem prime_115903 : Nat.Prime 115903 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (47,1), (137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_137

theorem prime_22253377 : Nat.Prime 22253377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (115903,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_115903

theorem prime_1951 : Nat.Prime 1951 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

theorem prime_42875177 : Nat.Prime 42875177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (41,1), (67,1), (1951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_67
  · exact prime_1951

theorem prime_31 : Nat.Prime 31 := by decide +kernel

theorem prime_181 : Nat.Prime 181 := by decide +kernel

theorem prime_43249589 : Nat.Prime 43249589 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (41,1), (47,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_41
  · exact prime_47
  · exact prime_181

theorem prime_29 : Nat.Prime 29 := by decide +kernel

theorem prime_113 : Nat.Prime 113 := by decide +kernel

theorem prime_8191 : Nat.Prime 8191 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (3,2), (5,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13

theorem prime_107367629 : Nat.Prime 107367629 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (29,1), (113,1), (8191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_113
  · exact prime_8191

theorem prime_11 : Nat.Prime 11 := by decide +kernel

theorem prime_173 : Nat.Prime 173 := by decide +kernel

theorem prime_281 : Nat.Prime 281 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_119782433 : Nat.Prime 119782433 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (11,1), (173,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_173
  · exact prime_281

theorem prime_61 : Nat.Prime 61 := by decide +kernel

theorem prime_71 : Nat.Prime 71 := by decide +kernel

theorem prime_17 : Nat.Prime 17 := by decide +kernel

theorem prime_953 : Nat.Prime 953 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

theorem prime_148587949 : Nat.Prime 148587949 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (61,1), (71,1), (953,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_71
  · exact prime_953

theorem prime_19 : Nat.Prime 19 := by decide +kernel

theorem prime_283 : Nat.Prime 283 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47

theorem prime_183076097 : Nat.Prime 183076097 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (7,1), (19,2), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_283

theorem prime_37 : Nat.Prime 37 := by decide +kernel

theorem prime_139 : Nat.Prime 139 := by decide +kernel

theorem prime_2503 : Nat.Prime 2503 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_139

theorem prime_184481113 : Nat.Prime 184481113 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,1), (37,1), (83,1), (2503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_83
  · exact prime_2503

theorem prime_231769777 : Nat.Prime 231769777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (7,1), (37,1), (103,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_103
  · exact prime_181

theorem prime_1237 : Nat.Prime 1237 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_49481 : Nat.Prime 49481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (1237,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1237

theorem prime_308761441 : Nat.Prime 308761441 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,5), (3,1), (5,1), (13,1), (49481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_49481

theorem prime_1973 : Nat.Prime 1973 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29

theorem prime_3947 : Nat.Prime 3947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1973

theorem prime_78941 : Nat.Prime 78941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (3947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3947

theorem prime_631529 : Nat.Prime 631529 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (78941,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_78941

theorem prime_520379897 : Nat.Prime 520379897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (103,1), (631529,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_631529

theorem prime_536903681 : Nat.Prime 536903681 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,15), (5,1), (29,1), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_113

theorem prime_191 : Nat.Prime 191 := by decide +kernel

theorem prime_3821 : Nat.Prime 3821 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_191

theorem prime_586477649 : Nat.Prime 586477649 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (53,1), (181,1), (3821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_181
  · exact prime_3821

theorem prime_109 : Nat.Prime 109 := by decide +kernel

theorem prime_23 : Nat.Prime 23 := by decide +kernel

theorem prime_5659 : Nat.Prime 5659 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (23,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_41

theorem prime_101863 : Nat.Prime 101863 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5659

theorem prime_666184021 : Nat.Prime 666184021 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (5,1), (109,1), (101863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_109
  · exact prime_101863

theorem prime_1459 : Nat.Prime 1459 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,6)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_1198107457 : Nat.Prime 1198107457 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (7,1), (13,1), (47,1), (1459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_47
  · exact prime_1459

theorem prime_4057 : Nat.Prime 4057 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (13,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

theorem prime_1692645313 : Nat.Prime 1692645313 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,1), (41,1), (53,1), (4057,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_53
  · exact prime_4057

theorem prime_349 : Nat.Prime 349 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

theorem prime_83761 : Nat.Prime 83761 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (5,1), (349,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_349

theorem prime_2559066073 : Nat.Prime 2559066073 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,1), (19,1), (67,1), (83761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_67
  · exact prime_83761

theorem prime_239 : Nat.Prime 239 := by decide +kernel

theorem prime_1913 : Nat.Prime 1913 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_239

theorem prime_1451 : Nat.Prime 1451 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29

theorem prime_8707 : Nat.Prime 8707 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (1451,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1451

theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (11,1), (1913,1), (8707,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1913
  · exact prime_8707

theorem prime_683 : Nat.Prime 683 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31

theorem prime_1367 : Nat.Prime 1367 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (683,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_683

theorem prime_10937 : Nat.Prime 10937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1367

theorem prime_3770202641 : Nat.Prime 3770202641 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (5,1), (31,1), (139,1), (10937,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_139
  · exact prime_10937

theorem prime_43 : Nat.Prime 43 := by decide +kernel

theorem prime_3511 : Nat.Prime 3511 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,3), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

theorem prime_266837 : Nat.Prime 266837 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (3511,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_3511

theorem prime_3855260977 : Nat.Prime 3855260977 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (7,1), (43,1), (266837,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_266837

theorem prime_65537 : Nat.Prime 65537 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,16)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact prime_2

theorem prime_4278255361 : Nat.Prime 4278255361 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,8), (3,1), (5,1), (17,1), (65537,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_65537

theorem prime_229 : Nat.Prime 229 := by decide +kernel

theorem prime_257 : Nat.Prime 257 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact prime_2

theorem prime_4562284561 : Nat.Prime 4562284561 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (5,1), (17,1), (19,1), (229,1), (257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_19
  · exact prime_229
  · exact prime_257

theorem prime_499 : Nat.Prime 499 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83

theorem prime_569 : Nat.Prime 569 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_71

theorem prime_567863 : Nat.Prime 567863 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (499,1), (569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_499
  · exact prime_569

theorem prime_4999465853 : Nat.Prime 4999465853 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (71,1), (567863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_71
  · exact prime_567863

theorem prime_192817 : Nat.Prime 192817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (13,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_103

theorem prime_5585522857 : Nat.Prime 5585522857 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (17,1), (71,1), (192817,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_71
  · exact prime_192817

theorem prime_5861 : Nat.Prime 5861 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_293

theorem prime_46889 : Nat.Prime 46889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5861,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5861

theorem prime_7484047069 : Nat.Prime 7484047069 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (47,1), (283,1), (46889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_283
  · exact prime_46889

theorem prime_79 : Nat.Prime 79 := by decide +kernel

theorem prime_1721 : Nat.Prime 1721 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43

theorem prime_271919 : Nat.Prime 271919 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (79,1), (1721,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_1721

theorem prime_2175353 : Nat.Prime 2175353 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (271919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_271919

theorem prime_4350707 : Nat.Prime 4350707 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (2175353,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2175353

theorem prime_8562191377 : Nat.Prime 8562191377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (41,1), (4350707,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_4350707

theorem prime_101 : Nat.Prime 101 := by decide +kernel

theorem prime_1067851 : Nat.Prime 1067851 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (5,2), (7,1), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_113

theorem prime_23492723 : Nat.Prime 23492723 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (1067851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1067851

theorem prime_9491060093 : Nat.Prime 9491060093 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (101,1), (23492723,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_23492723

theorem prime_281651 : Nat.Prime 281651 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,2), (43,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_131

theorem prime_19707683773 : Nat.Prime 19707683773 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,3), (17,1), (281651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_281651

theorem prime_1091 : Nat.Prime 1091 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_109

theorem prime_23592342593 : Nat.Prime 23592342593 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,1), (13,1), (47,1), (79,1), (1091,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_47
  · exact prime_79
  · exact prime_1091

theorem prime_1217 : Nat.Prime 1217 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_19

theorem prime_37831175201 : Nat.Prime 37831175201 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,2), (7,2), (13,1), (61,1), (1217,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_61
  · exact prime_1217

theorem prime_97 : Nat.Prime 97 := by decide +kernel

theorem prime_3299941 : Nat.Prime 3299941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,5), (5,1), (7,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_97

theorem prime_43717618369 : Nat.Prime 43717618369 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,2), (23,1), (3299941,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_3299941

theorem prime_307 : Nat.Prime 307 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_4951 : Nat.Prime 4951 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

theorem prime_43872038849 : Nat.Prime 43872038849 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (11,1), (41,1), (307,1), (4951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_41
  · exact prime_307
  · exact prime_4951

theorem prime_1054267 : Nat.Prime 1054267 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (29,1), (73,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_73
  · exact prime_83

theorem prime_69581623 : Nat.Prime 69581623 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (11,1), (1054267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1054267

theorem prime_46202197673 : Nat.Prime 46202197673 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (83,1), (69581623,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_69581623

theorem prime_149 : Nat.Prime 149 := by decide +kernel

theorem prime_443 : Nat.Prime 443 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17

theorem prime_660071 : Nat.Prime 660071 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (149,1), (443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_149
  · exact prime_443

theorem prime_242906129 : Nat.Prime 242906129 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (23,1), (660071,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_660071

theorem prime_54410972897 : Nat.Prime 54410972897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (242906129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_242906129

theorem prime_491 : Nat.Prime 491 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_983 : Nat.Prime 983 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (491,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_491

theorem prime_790333 : Nat.Prime 790333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (67,1), (983,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_983

theorem prime_88959882481 : Nat.Prime 88959882481 := by
  apply OMA.Pratt.verify (g := 26) (fs := [(2,4), (3,1), (5,1), (7,1), (67,1), (790333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_67
  · exact prime_790333

theorem prime_1327 : Nat.Prime 1327 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (13,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17

theorem prime_5309 : Nat.Prime 5309 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1327,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1327

theorem prime_209957719973 : Nat.Prime 209957719973 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,2), (7,2), (11,1), (13,1), (17,1), (83,1), (5309,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_17
  · exact prime_83
  · exact prime_5309

theorem prime_12973 : Nat.Prime 12973 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,2), (3,1), (23,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_47

theorem prime_38767 : Nat.Prime 38767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (7,1), (13,1), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_71

theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (61,1), (12973,1), (38767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_12973
  · exact prime_38767

theorem prime_733 : Nat.Prime 733 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

theorem prime_472287102421 : Nat.Prime 472287102421 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (5,1), (7,1), (17,1), (31,1), (41,1), (71,1), (733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_31
  · exact prime_41
  · exact prime_71
  · exact prime_733

theorem prime_28751 : Nat.Prime 28751 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,1), (5,4), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23

theorem prime_487824887233 : Nat.Prime 487824887233 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,5), (1091,1), (28751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1091
  · exact prime_28751

theorem prime_1049 : Nat.Prime 1049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_131

theorem prime_3461 : Nat.Prime 3461 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_173

theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (61,1), (251,1), (1049,1), (3461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_251
  · exact prime_1049
  · exact prime_3461

theorem prime_5419 : Nat.Prime 5419 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43

theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,3), (5,1), (11,1), (31,1), (41,1), (43,1), (5419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_31
  · exact prime_41
  · exact prime_43
  · exact prime_5419

theorem prime_2437 : Nat.Prime 2437 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29

theorem prime_7321 : Nat.Prime 7321 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61

theorem prime_2368179743873 : Nat.Prime 2368179743873 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (17,1), (61,1), (2437,1), (7321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_61
  · exact prime_2437
  · exact prime_7321

theorem prime_89 : Nat.Prime 89 := by decide +kernel

theorem prime_271 : Nat.Prime 271 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_1205951 : Nat.Prime 1205951 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,2), (89,1), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_89
  · exact prime_271

theorem prime_2879347902817 : Nat.Prime 2879347902817 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,5), (3,1), (7,1), (11,1), (17,1), (19,1), (1205951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_17
  · exact prime_19
  · exact prime_1205951

theorem prime_127 : Nat.Prime 127 := by decide +kernel

theorem prime_337 : Nat.Prime 337 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,4), (3,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_148471 : Nat.Prime 148471 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,2), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_101

theorem prime_4981857697937 : Nat.Prime 4981857697937 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (7,2), (127,1), (337,1), (148471,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_127
  · exact prime_337
  · exact prime_148471

theorem prime_59 : Nat.Prime 59 := by decide +kernel

theorem prime_827 : Nat.Prime 827 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_59

theorem prime_4001 : Nat.Prime 4001 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5

theorem prime_13235309 : Nat.Prime 13235309 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (827,1), (4001,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_827
  · exact prime_4001

theorem prime_5218735279937 : Nat.Prime 5218735279937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (61,1), (101,1), (13235309,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_101
  · exact prime_13235309

theorem prime_769 : Nat.Prime 769 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,8), (3,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_36913 : Nat.Prime 36913 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_769

theorem prime_248055361 : Nat.Prime 248055361 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (3,1), (5,1), (7,1), (36913,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_36913

theorem prime_8174912477117 : Nat.Prime 8174912477117 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (11,1), (107,1), (248055361,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_107
  · exact prime_248055361

theorem prime_2371 : Nat.Prime 2371 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_79

theorem prime_5303 : Nat.Prime 5303 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_241

theorem prime_10607 : Nat.Prime 10607 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (5303,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5303

theorem prime_9739278030221 : Nat.Prime 9739278030221 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (17,2), (67,1), (2371,1), (10607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_67
  · exact prime_2371
  · exact prime_10607

theorem prime_199 : Nat.Prime 199 := by decide +kernel

theorem prime_41231 : Nat.Prime 41231 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (7,1), (19,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_31

theorem prime_23528569104401 : Nat.Prime 23528569104401 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,2), (67,1), (107,1), (199,1), (41231,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_67
  · exact prime_107
  · exact prime_199
  · exact prime_41231

theorem prime_577 : Nat.Prime 577 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_2309 : Nat.Prime 2309 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (577,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_577

theorem prime_1861 : Nat.Prime 1861 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

theorem prime_85607 : Nat.Prime 85607 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (23,1), (1861,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_1861

theorem prime_684857 : Nat.Prime 684857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (85607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_85607

theorem prime_24517014940753 : Nat.Prime 24517014940753 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,4), (3,1), (17,1), (19,1), (2309,1), (684857,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_2309
  · exact prime_684857

theorem prime_179 : Nat.Prime 179 := by decide +kernel

theorem prime_17029 : Nat.Prime 17029 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,2), (11,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_43

theorem prime_6096383 : Nat.Prime 6096383 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (179,1), (17029,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_179
  · exact prime_17029

theorem prime_44479210368001 : Nat.Prime 44479210368001 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,10), (3,1), (5,3), (19,1), (6096383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_6096383

theorem prime_373 : Nat.Prime 373 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31

theorem prime_347 : Nat.Prime 347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_173

theorem prime_16657 : Nat.Prime 16657 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_347

theorem prime_166571 : Nat.Prime 166571 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (16657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_16657

theorem prime_2998279 : Nat.Prime 2998279 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (166571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_166571

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (5,1), (47,1), (373,1), (2998279,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47
  · exact prime_373
  · exact prime_2998279

theorem prime_463 : Nat.Prime 463 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

theorem prime_929 : Nat.Prime 929 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_29

theorem prime_7433 : Nat.Prime 7433 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (929,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_929

theorem prime_74323515777853 : Nat.Prime 74323515777853 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (11,1), (19,1), (79,1), (109,1), (463,1), (7433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_79
  · exact prime_109
  · exact prime_463
  · exact prime_7433

theorem prime_178481 : Nat.Prime 178481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (23,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_97

theorem prime_140737471578113 : Nat.Prime 140737471578113 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,24), (47,1), (178481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_178481

theorem prime_619 : Nat.Prime 619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_1831 : Nat.Prime 1831 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61

theorem prime_347891 : Nat.Prime 347891 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (19,1), (1831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_1831

theorem prime_333808138537249 : Nat.Prime 333808138537249 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (67,1), (241,1), (619,1), (347891,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_241
  · exact prime_619
  · exact prime_347891

theorem prime_1423 : Nat.Prime 1423 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79

theorem prime_5693 : Nat.Prime 5693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1423

theorem prime_74713 : Nat.Prime 74713 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (11,1), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_283

theorem prime_358429848460993 : Nat.Prime 358429848460993 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,6), (3,2), (7,1), (11,1), (19,1), (5693,1), (74713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_19
  · exact prime_5693
  · exact prime_74713

theorem prime_1181 : Nat.Prime 1181 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (5,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_59

theorem prime_127549 : Nat.Prime 127549 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (1181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1181

theorem prime_53951 : Nat.Prime 53951 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,2), (13,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_83

theorem prime_107903 : Nat.Prime 107903 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (53951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_53951

theorem prime_5826763 : Nat.Prime 5826763 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (107903,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107903

theorem prime_600503817460697 : Nat.Prime 600503817460697 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (101,1), (127549,1), (5826763,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_127549
  · exact prime_5826763

theorem prime_109097 : Nat.Prime 109097 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (1049,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1049

theorem prime_2621 : Nat.Prime 2621 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_131

theorem prime_15727 : Nat.Prime 15727 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2621,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2621

theorem prime_649301712182209 : Nat.Prime 649301712182209 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (3,4), (73,1), (15727,1), (109097,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_15727
  · exact prime_109097

theorem prime_157 : Nat.Prime 157 := by decide +kernel

theorem prime_359 : Nat.Prime 359 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_179

theorem prime_719 : Nat.Prime 719 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (359,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_359

theorem prime_2791 : Nat.Prime 2791 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

theorem prime_16747 : Nat.Prime 16747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (2791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2791

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,6), (5,1), (719,1), (16747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_719
  · exact prime_16747

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,11), (157,1), (3853149761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_157
  · exact prime_3853149761

theorem prime_601 : Nat.Prime 601 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_1613 : Nat.Prime 1613 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (13,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31

theorem prime_1801 : Nat.Prime 1801 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,2), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_1801439824104653 : Nat.Prime 1801439824104653 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (53,1), (157,1), (601,1), (1613,1), (1801,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_53
  · exact prime_157
  · exact prime_601
  · exact prime_1613
  · exact prime_1801

theorem prime_9623401 : Nat.Prime 9623401 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (5,2), (43,1), (373,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_373

theorem prime_1481 : Nat.Prime 1481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37

theorem prime_8887 : Nat.Prime 8887 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1481

theorem prime_622091 : Nat.Prime 622091 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,1), (8887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_8887

theorem prime_4501946625921233 : Nat.Prime 4501946625921233 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (47,1), (622091,1), (9623401,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_622091
  · exact prime_9623401

theorem prime_449 : Nat.Prime 449 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7

theorem prime_823 : Nat.Prime 823 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137

theorem prime_52673 : Nat.Prime 52673 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_823

theorem prime_1896229 : Nat.Prime 1896229 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (52673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_52673

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,3), (181,1), (1896229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_181
  · exact prime_1896229

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (449,1), (18533742247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_449
  · exact prime_18533742247

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (116503103764643,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_116503103764643

theorem prime_7237 : Nat.Prime 7237 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67

theorem prime_130267 : Nat.Prime 130267 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7237,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7237

theorem prime_389 : Nat.Prime 389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_97

theorem prime_2234417 : Nat.Prime 2234417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (359,1), (389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_359
  · exact prime_389

theorem prime_17875337 : Nat.Prime 17875337 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (2234417,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2234417

theorem prime_46571330499581 : Nat.Prime 46571330499581 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (130267,1), (17875337,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_130267
  · exact prime_17875337

theorem prime_64082150767423457 : Nat.Prime 64082150767423457 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (43,1), (46571330499581,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_46571330499581

theorem prime_1163 : Nat.Prime 1163 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_83

theorem prime_193 : Nat.Prime 193 := by decide +kernel

theorem prime_773 : Nat.Prime 773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_193

theorem prime_4639 : Nat.Prime 4639 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_773

theorem prime_431612561 : Nat.Prime 431612561 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (5,1), (1163,1), (4639,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1163
  · exact prime_4639

theorem prime_863225123 : Nat.Prime 863225123 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (431612561,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_431612561

theorem prime_69394460463940481 : Nat.Prime 69394460463940481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (11,1), (19,1), (601,1), (863225123,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_601
  · exact prime_863225123

theorem prime_421 : Nat.Prime 421 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_4211 : Nat.Prime 4211 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_421

theorem prime_16412467 : Nat.Prime 16412467 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (19,1), (131,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_131
  · exact prime_157

theorem prime_148067197374074653 : Nat.Prime 148067197374074653 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,3), (83,1), (239,1), (4211,1), (16412467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_239
  · exact prime_4211
  · exact prime_16412467

theorem prime_2801 : Nat.Prime 2801 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_3851 : Nat.Prime 3851 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11

theorem prime_7703 : Nat.Prime 7703 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3851

theorem prime_107843 : Nat.Prime 107843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (7703,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7703

theorem prime_215687 : Nat.Prime 215687 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (107843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_107843

theorem prime_1725497 : Nat.Prime 1725497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (215687,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_215687

theorem prime_5364759977671 : Nat.Prime 5364759977671 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (5,1), (37,1), (2801,1), (1725497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_2801
  · exact prime_1725497

theorem prime_473000157711296729 : Nat.Prime 473000157711296729 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (103,1), (107,1), (5364759977671,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_107
  · exact prime_5364759977671

theorem prime_3388727 : Nat.Prime 3388727 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,3), (19,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19
  · exact prime_67

theorem prime_2789747 : Nat.Prime 2789747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (67,1), (109,1), (191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_109
  · exact prime_191

theorem prime_549675408461419937 : Nat.Prime 549675408461419937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (23,1), (79,1), (2789747,1), (3388727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_79
  · exact prime_2789747
  · exact prime_3388727

theorem prime_211 : Nat.Prime 211 := by decide +kernel

theorem prime_223 : Nat.Prime 223 := by decide +kernel

theorem prime_51521 : Nat.Prime 51521 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (7,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_23

theorem prime_46531191151 : Nat.Prime 46531191151 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,4), (5,2), (223,1), (51521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_223
  · exact prime_51521

theorem prime_4746181497403 : Nat.Prime 4746181497403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (46531191151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_46531191151

theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (109,1), (211,1), (4746181497403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_109
  · exact prime_211
  · exact prime_4746181497403

theorem prime_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,32), (3,1), (5,1), (17,1), (257,1), (65537,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_257
  · exact prime_65537

theorem prime_2347 : Nat.Prime 2347 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_23

theorem prime_6679 : Nat.Prime 6679 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (7,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_53

theorem prime_26717 : Nat.Prime 26717 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (6679,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_6679

theorem prime_277 : Nat.Prime 277 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

theorem prime_9973 : Nat.Prime 9973 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (3,2), (277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_277

theorem prime_1416167 : Nat.Prime 1416167 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (71,1), (9973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_9973

theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,3), (7,1), (73,1), (2347,1), (26717,1), (1416167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_73
  · exact prime_2347
  · exact prime_26717
  · exact prime_1416167

theorem prime_379 : Nat.Prime 379 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_839323 : Nat.Prime 839323 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5), (11,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_157

theorem prime_10772254113289 : Nat.Prime 10772254113289 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,3), (3,1), (17,1), (83,1), (379,1), (839323,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_83
  · exact prime_379
  · exact prime_839323

theorem prime_53425037363873248657 : Nat.Prime 53425037363873248657 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (11,1), (31,1), (101,1), (10772254113289,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_31
  · exact prime_101
  · exact prime_10772254113289

theorem prime_3631 : Nat.Prime 3631 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,1), (5,1), (11,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

theorem prime_210599 : Nat.Prime 210599 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (29,1), (3631,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_3631

theorem prime_2753 : Nat.Prime 2753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_43

theorem prime_16519 : Nat.Prime 16519 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2753

theorem prime_32575469 : Nat.Prime 32575469 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (29,1), (16519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29
  · exact prime_16519

theorem prime_82324334351173 : Nat.Prime 82324334351173 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (210599,1), (32575469,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_210599
  · exact prime_32575469

theorem prime_3457622042749267 : Nat.Prime 3457622042749267 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (82324334351173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_82324334351173

theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (19,1), (109,1), (3457622042749267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_109
  · exact prime_3457622042749267

theorem prime_617 : Nat.Prime 617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11

theorem prime_4937 : Nat.Prime 4937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (617,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_617

theorem prime_28297 : Nat.Prime 28297 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131

theorem prime_1358257 : Nat.Prime 1358257 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (28297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_28297

theorem prime_562318399 : Nat.Prime 562318399 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (23,1), (1358257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_1358257

theorem prime_5552331871727 : Nat.Prime 5552331871727 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4937,1), (562318399,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4937
  · exact prime_562318399

theorem prime_181352306852476069537 : Nat.Prime 181352306852476069537 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (19,1), (47,1), (127,1), (5552331871727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_47
  · exact prime_127
  · exact prime_5552331871727

theorem prime_487 : Nat.Prime 487 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_4871 : Nat.Prime 4871 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_487

theorem prime_10884469 : Nat.Prime 10884469 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,2), (107,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_107
  · exact prime_173

theorem prime_9151 : Nat.Prime 9151 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61

theorem prime_1848503 : Nat.Prime 1848503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (101,1), (9151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_9151

theorem prime_373200722470799764577 : Nat.Prime 373200722470799764577 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (17,1), (4871,1), (1848503,1), (10884469,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_4871
  · exact prime_1848503
  · exact prime_10884469

theorem prime_5233 : Nat.Prime 5233 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,4), (3,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109

theorem prime_916978591 : Nat.Prime 916978591 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,3), (5,1), (11,1), (59,1), (5233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_59
  · exact prime_5233

theorem prime_12503 : Nat.Prime 12503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (19,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_47

theorem prime_36558773 : Nat.Prime 36558773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (43,1), (12503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_43
  · exact prime_12503

theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,2), (79,1), (36558773,1), (916978591,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_36558773
  · exact prime_916978591

theorem prime_593 : Nat.Prime 593 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_37

theorem prime_390347 : Nat.Prime 390347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,2), (1613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1613

theorem prime_2137 : Nat.Prime 2137 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89

theorem prime_12823 : Nat.Prime 12823 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2137

theorem prime_138103711 : Nat.Prime 138103711 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (359,1), (12823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_359
  · exact prime_12823

theorem prime_1141629180401976895873 : Nat.Prime 1141629180401976895873 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,2), (31,1), (593,1), (390347,1), (138103711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_593
  · exact prime_390347
  · exact prime_138103711

theorem prime_33403 : Nat.Prime 33403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (19,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_293

theorem prime_2299571 : Nat.Prime 2299571 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,2), (13,1), (19,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_19

theorem prime_1553 : Nat.Prime 1553 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_97

theorem prime_652261 : Nat.Prime 652261 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (7,1), (1553,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1553

theorem prime_65226101 : Nat.Prime 65226101 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (652261,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_652261

theorem prime_4889940029309876547089 : Nat.Prime 4889940029309876547089 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (61,1), (33403,1), (2299571,1), (65226101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_33403
  · exact prime_2299571
  · exact prime_65226101

theorem prime_12497 : Nat.Prime 12497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (11,1), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_71

theorem prime_367 : Nat.Prime 367 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

theorem prime_2203 : Nat.Prime 2203 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_367

theorem prime_1783 : Nat.Prime 1783 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,4), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (139,1), (1783,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_139
  · exact prime_1783

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (6939437,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_6939437

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (2203,1), (55515497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2203
  · exact prime_55515497

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,9), (3,5), (5,1), (12497,1), (733803839347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_12497
  · exact prime_733803839347

theorem prime_24071 : Nat.Prime 24071 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (29,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_83

theorem prime_288853 : Nat.Prime 288853 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (24071,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_24071

theorem prime_46751 : Nat.Prime 46751 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,3), (11,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_17

theorem prime_93503 : Nat.Prime 93503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (46751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_46751

theorem prime_3295051891199 : Nat.Prime 3295051891199 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (61,1), (93503,1), (288853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_93503
  · exact prime_288853

theorem prime_434946849638269 : Nat.Prime 434946849638269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (11,1), (3295051891199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_3295051891199

theorem prime_5770338946481798744593 : Nat.Prime 5770338946481798744593 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (23,1), (61,1), (197,1), (434946849638269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_61
  · exact prime_197
  · exact prime_434946849638269

theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,37), (3,3), (5,1), (7,1), (13,1), (19,1), (37,1), (73,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_19
  · exact prime_37
  · exact prime_73
  · exact prime_109

theorem prime_757 : Nat.Prime 757 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_409 : Nat.Prime 409 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,3), (3,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_13907 : Nat.Prime 13907 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17,1), (409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_409

theorem prime_128083471 : Nat.Prime 128083471 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (307,1), (13907,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_307
  · exact prime_13907

theorem prime_33045535519 : Nat.Prime 33045535519 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (43,1), (128083471,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_128083471

theorem prime_550340348533427 : Nat.Prime 550340348533427 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (757,1), (33045535519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_757
  · exact prime_33045535519

theorem prime_42926547185607307 : Nat.Prime 42926547185607307 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (13,1), (550340348533427,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_550340348533427

theorem prime_10920513604018498900801 : Nat.Prime 10920513604018498900801 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,1), (5,2), (53,1), (42926547185607307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_53
  · exact prime_42926547185607307

theorem prime_124679 : Nat.Prime 124679 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (17,1), (19,1), (193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_19
  · exact prime_193

theorem prime_2489477 : Nat.Prime 2489477 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (11,1), (29,1), (1951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_29
  · exact prime_1951

theorem prime_31659321294067 : Nat.Prime 31659321294067 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (17,1), (124679,1), (2489477,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_124679
  · exact prime_2489477

theorem prime_11699557817717358904481 : Nat.Prime 11699557817717358904481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (11,1), (19,1), (43,1), (257,1), (31659321294067,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_43
  · exact prime_257
  · exact prime_31659321294067

theorem prime_1373 : Nat.Prime 1373 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7

theorem prime_829 : Nat.Prime 829 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

theorem prime_202277 : Nat.Prime 202277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (61,1), (829,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_829

theorem prime_797 : Nat.Prime 797 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_199

theorem prime_191281 : Nat.Prime 191281 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,1), (5,1), (797,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_797

theorem prime_15079116213901326178369 : Nat.Prime 15079116213901326178369 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,2), (7,2), (89,1), (113,1), (1373,1), (191281,1), (202277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_89
  · exact prime_113
  · exact prime_1373
  · exact prime_191281
  · exact prime_202277

theorem prime_162917 : Nat.Prime 162917 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,2), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_241

theorem prime_311570027 : Nat.Prime 311570027 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (29,1), (31,1), (149,1), (1163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_31
  · exact prime_149
  · exact prime_1163

theorem prime_7390441040441 : Nat.Prime 7390441040441 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (593,1), (311570027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_593
  · exact prime_311570027

theorem prime_14780882080883 : Nat.Prime 14780882080883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7390441040441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7390441040441

theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (59,1), (103,1), (162917,1), (14780882080883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_103
  · exact prime_162917
  · exact prime_14780882080883

theorem prime_2531 : Nat.Prime 2531 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (11,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_23

theorem prime_1979 : Nat.Prime 1979 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_43

theorem prime_47497 : Nat.Prime 47497 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (1979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1979

theorem prime_189989 : Nat.Prime 189989 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (47497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_47497

theorem prime_379979 : Nat.Prime 379979 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (189989,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_189989

theorem prime_97859369123353 : Nat.Prime 97859369123353 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (67,1), (197,1), (271,1), (379979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_197
  · exact prime_271
  · exact prime_379979

theorem prime_167773885276849215533569 : Nat.Prime 167773885276849215533569 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,9), (3,3), (7,2), (2531,1), (97859369123353,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2531
  · exact prime_97859369123353

theorem prime_1033 : Nat.Prime 1033 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43

theorem prime_6199 : Nat.Prime 6199 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1033,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1033

theorem prime_78697 : Nat.Prime 78697 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (1093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1093

theorem prime_1100639243449 : Nat.Prime 1100639243449 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,4), (113,1), (191,1), (78697,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113
  · exact prime_191
  · exact prime_78697

theorem prime_579017791994999956106149 : Nat.Prime 579017791994999956106149 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,7), (89,1), (109,1), (6199,1), (1100639243449,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_109
  · exact prime_6199
  · exact prime_1100639243449

theorem prime_121369 : Nat.Prime 121369 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (13,1), (389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_389

theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,40), (7,1), (79,1), (8191,1), (121369,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_79
  · exact prime_8191
  · exact prime_121369

theorem prime_263 : Nat.Prime 263 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_131

theorem prime_419 : Nat.Prime 419 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19

theorem prime_2687 : Nat.Prime 2687 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (17,1), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_79

theorem prime_7393 : Nat.Prime 7393 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

theorem prime_219974503780354777 : Nat.Prime 219974503780354777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (53,1), (79,1), (263,1), (419,1), (2687,1), (7393,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_79
  · exact prime_263
  · exact prime_419
  · exact prime_2687
  · exact prime_7393

theorem prime_1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (17,1), (43,1), (277,1), (219974503780354777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_43
  · exact prime_277
  · exact prime_219974503780354777

theorem prime_607 : Nat.Prime 607 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101

theorem prime_185450641 : Nat.Prime 185450641 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (5,1), (19,1), (67,1), (607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_67
  · exact prime_607

theorem prime_1112703847 : Nat.Prime 1112703847 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (185450641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_185450641

theorem prime_158659669416276489761 : Nat.Prime 158659669416276489761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (13,1), (17,1), (19,1), (373,1), (569,1), (1112703847,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_19
  · exact prime_373
  · exact prime_569
  · exact prime_1112703847

theorem prime_317319338832552979523 : Nat.Prime 317319338832552979523 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (158659669416276489761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_158659669416276489761

theorem prime_3970299567472902879791777 : Nat.Prime 3970299567472902879791777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (17,1), (23,1), (317319338832552979523,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_23
  · exact prime_317319338832552979523

theorem prime_397 : Nat.Prime 397 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_2113 : Nat.Prime 2113 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,2), (43,1), (127,1), (337,1), (5419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_127
  · exact prime_337
  · exact prime_5419

theorem prime_123794003928545064364330189 : Nat.Prime 123794003928545064364330189 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (23,1), (89,1), (397,1), (683,1), (2113,1), (2932031007403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_89
  · exact prime_397
  · exact prime_683
  · exact prime_2113
  · exact prime_2932031007403

theorem prime_353 : Nat.Prime 353 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_11

theorem prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (5,1), (23,1), (89,1), (353,1), (397,1), (683,1), (2113,1), (2931542417,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_89
  · exact prime_353
  · exact prime_397
  · exact prime_683
  · exact prime_2113
  · exact prime_2931542417

theorem prime_91813 : Nat.Prime 91813 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (1093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1093

theorem prime_547 : Nat.Prime 547 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

theorem prime_1103 : Nat.Prime 1103 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29

theorem prime_1653701519 : Nat.Prime 1653701519 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (19,1), (23,1), (137,1), (1973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_23
  · exact prime_137
  · exact prime_1973

theorem prime_143675413657196977 : Nat.Prime 143675413657196977 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (547,1), (1103,1), (1653701519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_547
  · exact prime_1103
  · exact prime_1653701519

theorem prime_37866809061660057264219253397 : Nat.Prime 37866809061660057264219253397 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (19,1), (107,1), (353,1), (91813,1), (143675413657196977,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_107
  · exact prime_353
  · exact prime_91813
  · exact prime_143675413657196977

theorem prime_673 : Nat.Prime 673 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply OMA.Pratt.verify (g := 47) (fs := [(2,8), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_97
  · exact prime_193
  · exact prime_241
  · exact prime_673
  · exact prime_65537
  · exact prime_22253377

theorem prime_580231 : Nat.Prime 580231 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (5,1), (7,1), (307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_307

theorem prime_39371 : Nat.Prime 39371 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (31,1), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_127

theorem prime_423991 : Nat.Prime 423991 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,1), (7,1), (673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_673

theorem prime_218844570055711 : Nat.Prime 218844570055711 := by
  apply OMA.Pratt.verify (g := 12) (fs := [(2,1), (3,1), (5,1), (19,1), (23,1), (39371,1), (423991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_23
  · exact prime_39371
  · exact prime_423991

theorem prime_82280195167144119832390568177 : Nat.Prime 82280195167144119832390568177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (13,1), (17,1), (29,1), (71,1), (89,1), (580231,1), (218844570055711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_29
  · exact prime_71
  · exact prime_89
  · exact prime_580231
  · exact prime_218844570055711

theorem prime_859 : Nat.Prime 859 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13

theorem prime_90841 : Nat.Prime 90841 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (5,1), (757,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_757

theorem prime_137089 : Nat.Prime 137089 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,7), (3,2), (7,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17

theorem prime_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 := by
  apply OMA.Pratt.verify (g := 83) (fs := [(2,4), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (257,1), (421,1), (673,1), (859,1), (90841,1), (137089,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_97
  · exact prime_257
  · exact prime_421
  · exact prime_673
  · exact prime_859
  · exact prime_90841
  · exact prime_137089

theorem prime_6619 : Nat.Prime 6619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (1103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1103

theorem prime_1021 : Nat.Prime 1021 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (5,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

theorem prime_12253 : Nat.Prime 12253 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (1021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1021

theorem prime_2017 : Nat.Prime 2017 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_201701 : Nat.Prime 201701 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (2017,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2017

theorem prime_33885769 : Nat.Prime 33885769 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (7,1), (201701,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_201701

theorem prime_184349833435309 : Nat.Prime 184349833435309 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (37,1), (12253,1), (33885769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_12253
  · exact prime_33885769

theorem prime_84179842077657862011867889681 : Nat.Prime 84179842077657862011867889681 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,4), (3,2), (5,1), (7,1), (13,1), (17,1), (241,1), (257,1), (6619,1), (184349833435309,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_241
  · exact prime_257
  · exact prime_6619
  · exact prime_184349833435309

theorem prime_509 : Nat.Prime 509 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_127

theorem prime_1019 : Nat.Prime 1019 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (509,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_509

theorem prime_2039 : Nat.Prime 2039 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (1019,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1019

theorem prime_4079 : Nat.Prime 4079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (2039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2039

theorem prime_419651 : Nat.Prime 419651 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (7,1), (11,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_109

theorem prime_3357209 : Nat.Prime 3357209 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (419651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_419651

theorem prime_301269221243 : Nat.Prime 301269221243 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (4079,1), (3357209,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_4079
  · exact prime_3357209

theorem prime_313 : Nat.Prime 313 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

theorem prime_20021 : Nat.Prime 20021 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (7,1), (11,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13

theorem prime_1721807 : Nat.Prime 1721807 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (43,1), (20021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_20021

theorem prime_1274137181 : Nat.Prime 1274137181 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (37,1), (1721807,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_1721807

theorem prime_24725906134487 : Nat.Prime 24725906134487 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (31,1), (313,1), (1274137181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_313
  · exact prime_1274137181

theorem prime_17631969887860014158574508770817 : Nat.Prime 17631969887860014158574508770817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,9), (3,1), (23,1), (67,1), (301269221243,1), (24725906134487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_67
  · exact prime_301269221243
  · exact prime_24725906134487

theorem prime_7494271 : Nat.Prime 7494271 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (127,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_127
  · exact prime_281

theorem prime_167 : Nat.Prime 167 := by decide +kernel

theorem prime_1877 : Nat.Prime 1877 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_67

theorem prime_422542733 : Nat.Prime 422542733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (167,1), (337,1), (1877,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_167
  · exact prime_337
  · exact prime_1877

theorem prime_31051 : Nat.Prime 31051 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,3), (5,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

theorem prime_21797803 : Nat.Prime 21797803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (13,1), (31051,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_31051

theorem prime_20946001591429012199281424246257 : Nat.Prime 20946001591429012199281424246257 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (53,1), (101,1), (1181,1), (7494271,1), (21797803,1), (422542733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_101
  · exact prime_1181
  · exact prime_7494271
  · exact prime_21797803
  · exact prime_422542733

theorem prime_677 : Nat.Prime 677 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_13

theorem prime_18061 : Nat.Prime 18061 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (7,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_43

theorem prime_1259 : Nat.Prime 1259 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37

theorem prime_78059 : Nat.Prime 78059 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (31,1), (1259,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_1259

theorem prime_1358382719 : Nat.Prime 1358382719 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (7,1), (11,1), (113,1), (78059,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_113
  · exact prime_78059

theorem prime_57503 : Nat.Prime 57503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (28751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_28751

theorem prime_296370463 : Nat.Prime 296370463 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (859,1), (57503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_859
  · exact prime_57503

theorem prime_2415507092167373383 : Nat.Prime 2415507092167373383 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (296370463,1), (1358382719,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_296370463
  · exact prime_1358382719

theorem prime_94455684953484563055991838558081 : Nat.Prime 94455684953484563055991838558081 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (19,1), (263,1), (677,1), (18061,1), (2415507092167373383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_263
  · exact prime_677
  · exact prime_18061
  · exact prime_2415507092167373383

theorem prime_10384593717069655112945804582584321 : Nat.Prime 10384593717069655112945804582584321 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,57), (3,1), (5,1), (17,1), (29,1), (43,1), (113,1), (127,1), (15790321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_29
  · exact prime_43
  · exact prime_113
  · exact prime_127
  · exact prime_15790321

theorem prime_582971 : Nat.Prime 582971 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (97,1), (601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_97
  · exact prime_601

theorem prime_31728297889 : Nat.Prime 31728297889 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,5), (3,3), (7,1), (17,1), (421,1), (733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_421
  · exact prime_733

theorem prime_751 : Nat.Prime 751 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_99133 : Nat.Prime 99133 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (11,1), (751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_751

theorem prime_2333 : Nat.Prime 2333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_53

theorem prime_223969 : Nat.Prime 223969 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,5), (3,1), (2333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2333

theorem prime_1021325068343 : Nat.Prime 1021325068343 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (23,1), (99133,1), (223969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_99133
  · exact prime_223969

theorem prime_1231386428375819529861227 : Nat.Prime 1231386428375819529861227 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (31728297889,1), (1021325068343,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_31728297889
  · exact prime_1021325068343

theorem prime_12243864122465612155106392056552353 : Nat.Prime 12243864122465612155106392056552353 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (13,1), (41,1), (582971,1), (1231386428375819529861227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_41
  · exact prime_582971
  · exact prime_1231386428375819529861227

theorem prime_2963 : Nat.Prime 2963 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1481

theorem prime_36753053 : Nat.Prime 36753053 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (443,1), (2963,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_443
  · exact prime_2963

theorem prime_2683 : Nat.Prime 2683 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149

theorem prime_9749 : Nat.Prime 9749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (2437,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2437

theorem prime_116989 : Nat.Prime 116989 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (9749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9749

theorem prime_1255525949 : Nat.Prime 1255525949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (2683,1), (116989,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2683
  · exact prime_116989

theorem prime_1549 : Nat.Prime 1549 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43

theorem prime_6197 : Nat.Prime 6197 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1549,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1549

theorem prime_1335912079 : Nat.Prime 1335912079 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (19,1), (31,1), (61,1), (6197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_31
  · exact prime_61
  · exact prime_6197

theorem prime_32061889897 : Nat.Prime 32061889897 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (1335912079,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1335912079

theorem prime_25136521679249 : Nat.Prime 25136521679249 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,2), (32061889897,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_32061889897

theorem prime_37414057161322375957408148834323969 : Nat.Prime 37414057161322375957408148834323969 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,9), (3,2), (7,1), (36753053,1), (1255525949,1), (25136521679249,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_36753053
  · exact prime_1255525949
  · exact prime_25136521679249

theorem prime_1949 : Nat.Prime 1949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_487

theorem prime_109367 : Nat.Prime 109367 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (149,1), (367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_149
  · exact prime_367

theorem prime_317371 : Nat.Prime 317371 := by
  apply OMA.Pratt.verify (g := 12) (fs := [(2,1), (3,1), (5,1), (71,1), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_71
  · exact prime_149

theorem prime_33641327 : Nat.Prime 33641327 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (53,1), (317371,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_317371

theorem prime_34061 : Nat.Prime 34061 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (13,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_131

theorem prime_821 : Nat.Prime 821 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41

theorem prime_16421 : Nat.Prime 16421 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_821

theorem prime_32843 : Nat.Prime 32843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (16421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_16421

theorem prime_65687 : Nat.Prime 65687 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (32843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_32843

theorem prime_572765416193 : Nat.Prime 572765416193 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (34061,1), (65687,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_34061
  · exact prime_65687

theorem prime_37802517468739 : Nat.Prime 37802517468739 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (572765416193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_572765416193

theorem prime_335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (17,1), (569,1), (1949,1), (109367,1), (33641327,1), (37802517468739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_569
  · exact prime_1949
  · exact prime_109367
  · exact prime_33641327
  · exact prime_37802517468739

theorem prime_378953 : Nat.Prime 378953 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (67,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_67
  · exact prime_101

theorem prime_2953 : Nat.Prime 2953 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,2), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41

theorem prime_1252073 : Nat.Prime 1252073 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (53,1), (2953,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_2953

theorem prime_599 : Nat.Prime 599 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (13,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_23

theorem prime_2150411 : Nat.Prime 2150411 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (359,1), (599,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_359
  · exact prime_599

theorem prime_4300823 : Nat.Prime 4300823 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (2150411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2150411

theorem prime_8601647 : Nat.Prime 8601647 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4300823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_4300823

theorem prime_2843 : Nat.Prime 2843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29

theorem prime_90977 : Nat.Prime 90977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (2843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2843

theorem prime_749650481 : Nat.Prime 749650481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (103,1), (90977,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103
  · exact prime_90977

theorem prime_64589225536022735560889 : Nat.Prime 64589225536022735560889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1252073,1), (8601647,1), (749650481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_1252073
  · exact prime_8601647
  · exact prime_749650481

theorem prime_52379240878942186737271918124381 : Nat.Prime 52379240878942186737271918124381 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (107,1), (378953,1), (64589225536022735560889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_107
  · exact prime_378953
  · exact prime_64589225536022735560889

theorem prime_442499826945303593556473164314770689 : Nat.Prime 442499826945303593556473164314770689 := by
  apply OMA.Pratt.verify (g := 46) (fs := [(2,8), (3,1), (11,1), (52379240878942186737271918124381,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_52379240878942186737271918124381

theorem prime_39383 : Nat.Prime 39383 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (29,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29
  · exact prime_97

theorem prime_941 : Nat.Prime 941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47

theorem prime_7529 : Nat.Prime 7529 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (941,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_941

theorem prime_2293 : Nat.Prime 2293 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_191

theorem prime_880513 : Nat.Prime 880513 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,1), (2293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2293

theorem prime_5283079 : Nat.Prime 5283079 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (880513,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_880513

theorem prime_1777 : Nat.Prime 1777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

theorem prime_833171329 : Nat.Prime 833171329 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,7), (3,2), (11,1), (37,1), (1777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_37
  · exact prime_1777

theorem prime_1224761853631 : Nat.Prime 1224761853631 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,1), (3,1), (5,1), (7,2), (833171329,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_833171329

theorem prime_12382342340209411 : Nat.Prime 12382342340209411 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (337,1), (1224761853631,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_337
  · exact prime_1224761853631

theorem prime_6017818377341773747 : Nat.Prime 6017818377341773747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,5), (12382342340209411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_12382342340209411

theorem prime_9200725871078697500072796227876997617 : Nat.Prime 9200725871078697500072796227876997617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (61,1), (7529,1), (39383,1), (5283079,1), (6017818377341773747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_7529
  · exact prime_39383
  · exact prime_5283079
  · exact prime_6017818377341773747

theorem prime_20249 : Nat.Prime 20249 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (2531,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2531

theorem prime_557 : Nat.Prime 557 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_139

theorem prime_66841 : Nat.Prime 66841 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (557,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_557

theorem prime_5105341 : Nat.Prime 5105341 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (5,1), (113,1), (251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_113
  · exact prime_251

theorem prime_38039 : Nat.Prime 38039 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (11,1), (13,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_19

theorem prime_76079 : Nat.Prime 76079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (38039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_38039

theorem prime_608633 : Nat.Prime 608633 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (76079,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_76079

theorem prime_20528439005046674987321 : Nat.Prime 20528439005046674987321 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1), (353,1), (66841,1), (608633,1), (5105341,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_353
  · exact prime_66841
  · exact prime_608633
  · exact prime_5105341

theorem prime_347464358599420020835395247 : Nat.Prime 347464358599420020835395247 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (7,1), (13,1), (31,1), (20528439005046674987321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_31
  · exact prime_20528439005046674987321

theorem prime_63406006407727721042109834220642811713 : Nat.Prime 63406006407727721042109834220642811713 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,1), (11,1), (17,1), (251,1), (20249,1), (347464358599420020835395247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_251
  · exact prime_20249
  · exact prime_347464358599420020835395247

theorem prime_9767 : Nat.Prime 9767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_257

theorem prime_414570151 : Nat.Prime 414570151 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5), (5,2), (149,1), (229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_149
  · exact prime_229

theorem prime_1150846739177 : Nat.Prime 1150846739177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (347,1), (414570151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_347
  · exact prime_414570151

theorem prime_11701 : Nat.Prime 11701 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,2), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

theorem prime_4603 : Nat.Prime 4603 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (13,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_59

theorem prime_21211 : Nat.Prime 21211 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (7,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_101

theorem prime_1562147729 : Nat.Prime 1562147729 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (4603,1), (21211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4603
  · exact prime_21211

theorem prime_2543176502813 : Nat.Prime 2543176502813 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (37,1), (1562147729,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_37
  · exact prime_1562147729

theorem prime_661225890731381 : Nat.Prime 661225890731381 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (13,1), (2543176502813,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_2543176502813

theorem prime_99183883609707151 : Nat.Prime 99183883609707151 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,1), (5,2), (661225890731381,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_661225890731381

theorem prime_6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (11701,1), (99183883609707151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11701
  · exact prime_99183883609707151

theorem prime_275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (11,1), (9767,1), (1150846739177,1), (6963303732703100243107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_9767
  · exact prime_1150846739177
  · exact prime_6963303732703100243107

theorem prime_433 : Nat.Prime 433 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_269 : Nat.Prime 269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_67

theorem prime_38737 : Nat.Prime 38737 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_269

theorem prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,3), (5,1), (7,1), (13,1), (19,1), (37,1), (73,1), (97,1), (109,1), (241,1), (257,1), (433,1), (577,1), (673,1), (38737,1), (487824887233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_19
  · exact prime_37
  · exact prime_73
  · exact prime_97
  · exact prime_109
  · exact prime_241
  · exact prime_257
  · exact prime_433
  · exact prime_577
  · exact prime_673
  · exact prime_38737
  · exact prime_487824887233

theorem prime_331 : Nat.Prime 331 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

theorem prime_13903 : Nat.Prime 13903 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (331,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_331

theorem prime_192613 : Nat.Prime 192613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (2293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2293

theorem prime_9344311 : Nat.Prime 9344311 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (41,1), (71,1), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_71
  · exact prime_107

theorem prime_3476083693 : Nat.Prime 3476083693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (31,1), (9344311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_9344311

theorem prime_2473 : Nat.Prime 2473 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_1607825897 : Nat.Prime 1607825897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (181,1), (449,1), (2473,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_181
  · exact prime_449
  · exact prime_2473

theorem prime_8171 : Nat.Prime 8171 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (19,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_43

theorem prime_44285823139 : Nat.Prime 44285823139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (463,1), (1951,1), (8171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_463
  · exact prime_1951
  · exact prime_8171

theorem prime_16633 : Nat.Prime 16633 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,3), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

theorem prime_367711 : Nat.Prime 367711 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (17,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_103

theorem prime_428129594411 : Nat.Prime 428129594411 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,1), (16633,1), (367711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_16633
  · exact prime_367711

theorem prime_9008702925596263 : Nat.Prime 9008702925596263 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (167,1), (428129594411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_167
  · exact prime_428129594411

theorem prime_111613121628222758928494408738855947447 : Nat.Prime 111613121628222758928494408738855947447 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (29,1), (1607825897,1), (44285823139,1), (9008702925596263,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_1607825897
  · exact prime_44285823139
  · exact prime_9008702925596263

theorem prime_1113767094422199900605896348724787045161997478687751948513969 : Nat.Prime 1113767094422199900605896348724787045161997478687751948513969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (67,1), (13903,1), (192613,1), (3476083693,1), (111613121628222758928494408738855947447,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_13903
  · exact prime_192613
  · exact prime_3476083693
  · exact prime_111613121628222758928494408738855947447

theorem prime_1789 : Nat.Prime 1789 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149

theorem prime_5039 : Nat.Prime 5039 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (11,1), (229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_229

theorem prime_10079 : Nat.Prime 10079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5039

theorem prime_761 : Nat.Prime 761 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (5,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

theorem prime_9133 : Nat.Prime 9133 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_761

theorem prime_876769 : Nat.Prime 876769 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (9133,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9133

theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (1789,1), (10079,1), (876769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_1789
  · exact prime_10079
  · exact prime_876769

theorem prime_8861 : Nat.Prime 8861 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_443

theorem prime_1699 : Nat.Prime 1699 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_283

theorem prime_10608557 : Nat.Prime 10608557 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (223,1), (1699,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_223
  · exact prime_1699

theorem prime_16879 : Nat.Prime 16879 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (29,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_97

theorem prime_100297 : Nat.Prime 100297 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,2), (7,1), (199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_199

theorem prime_1604753 : Nat.Prime 1604753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (100297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_100297

theorem prime_41723579 : Nat.Prime 41723579 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (1604753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1604753

theorem prime_83447159 : Nat.Prime 83447159 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (41723579,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_41723579

theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (16879,1), (83447159,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_16879
  · exact prime_83447159

theorem prime_20939 : Nat.Prime 20939 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (19,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29

theorem prime_10948139 : Nat.Prime 10948139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (29,2), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_29
  · exact prime_283

theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (7,1), (10948139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_10948139

theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (6130957841,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6130957841

theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (20939,1), (220714482277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_20939
  · exact prime_220714482277

theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (8861,1), (10608557,1), (25353082741699,1), (9243081088796207,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_8861
  · exact prime_10608557
  · exact prime_25353082741699
  · exact prime_9243081088796207

theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply OMA.Pratt.verify (g := 43) (fs := [(2,11), (3,1), (5,1), (7,1), (13,1), (31618624099079,1), (1057372046781162536274034354686893329625329,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_31618624099079
  · exact prime_1057372046781162536274034354686893329625329

theorem prime_286453 : Nat.Prime 286453 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (73,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_109

theorem prime_12183418997 : Nat.Prime 12183418997 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,3), (31,1), (286453,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_31
  · exact prime_286453

theorem prime_5581 : Nat.Prime 5581 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

theorem prime_233 : Nat.Prime 233 := by decide +kernel

theorem prime_525649 : Nat.Prime 525649 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (47,1), (233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_233

theorem prime_274213858833569 : Nat.Prime 274213858833569 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (23,1), (127,1), (5581,1), (525649,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_127
  · exact prime_5581
  · exact prime_525649

theorem prime_54294344049046663 : Nat.Prime 54294344049046663 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (11,1), (274213858833569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_274213858833569

theorem prime_1109 : Nat.Prime 1109 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_277

theorem prime_2777 : Nat.Prime 2777 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_347

theorem prime_12318773 : Nat.Prime 12318773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1109,1), (2777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1109
  · exact prime_2777

theorem prime_66915574937 : Nat.Prime 66915574937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (97,1), (12318773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_97
  · exact prime_12318773

theorem prime_14947 : Nat.Prime 14947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (47,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_53

theorem prime_30817 : Nat.Prime 30817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107

theorem prime_123269 : Nat.Prime 123269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (30817,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_30817

theorem prime_15739 : Nat.Prime 15739 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (43,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_61

theorem prime_77624749 : Nat.Prime 77624749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (137,1), (15739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137
  · exact prime_15739

theorem prime_67221155606245628291 : Nat.Prime 67221155606245628291 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (47,1), (14947,1), (123269,1), (77624749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47
  · exact prime_14947
  · exact prime_123269
  · exact prime_77624749

theorem prime_1151524422482295553314574782122753 : Nat.Prime 1151524422482295553314574782122753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (66915574937,1), (67221155606245628291,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_66915574937
  · exact prime_67221155606245628291

theorem prime_23877558370585153535255125267231814835993843079185883107034076803873 : Nat.Prime 23877558370585153535255125267231814835993843079185883107034076803873 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,5), (3,3), (7,1), (71,1), (73,1), (12183418997,1), (54294344049046663,1), (1151524422482295553314574782122753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_73
  · exact prime_12183418997
  · exact prime_54294344049046663
  · exact prime_1151524422482295553314574782122753

theorem prime_8641 : Nat.Prime 8641 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,6), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_631 : Nat.Prime 631 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_6311 : Nat.Prime 6311 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (631,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_631

theorem prime_19741073063 : Nat.Prime 19741073063 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (181,1), (6311,1), (8641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_181
  · exact prime_6311
  · exact prime_8641

theorem prime_13640108067920568175723 : Nat.Prime 13640108067920568175723 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (11,1), (19,1), (23,1), (29,1), (263,1), (349,1), (19741073063,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_23
  · exact prime_29
  · exact prime_263
  · exact prime_349
  · exact prime_19741073063

theorem prime_3943 : Nat.Prime 3943 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

theorem prime_15773 : Nat.Prime 15773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3943,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3943

theorem prime_31547 : Nat.Prime 31547 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (15773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_15773

theorem prime_820223 : Nat.Prime 820223 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (13,1), (31547,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31547

theorem prime_11483123 : Nat.Prime 11483123 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (820223,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_820223

theorem prime_22966247 : Nat.Prime 22966247 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11483123,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_11483123

theorem prime_2281099517029 : Nat.Prime 2281099517029 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (31,1), (89,1), (22966247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_89
  · exact prime_22966247

theorem prime_218611 : Nat.Prime 218611 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (5,1), (7,1), (347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_347

theorem prime_1531 : Nat.Prime 1531 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

theorem prime_4346761 : Nat.Prime 4346761 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,3), (3,1), (5,1), (11,1), (37,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_37
  · exact prime_89

theorem prime_146407604003 : Nat.Prime 146407604003 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (1531,1), (4346761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1531
  · exact prime_4346761

theorem prime_74922425215946565875713 : Nat.Prime 74922425215946565875713 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,11), (3,2), (127,1), (218611,1), (146407604003,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_127
  · exact prime_218611
  · exact prime_146407604003

theorem prime_2734488127595793319170560907856266833 : Nat.Prime 2734488127595793319170560907856266833 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (2281099517029,1), (74922425215946565875713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2281099517029
  · exact prime_74922425215946565875713

theorem prime_197107422273014301919781414466039325387889623676342705850752210599969 : Nat.Prime 197107422273014301919781414466039325387889623676342705850752210599969 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,5), (3,3), (31,1), (191,1), (1033,1), (13640108067920568175723,1), (2734488127595793319170560907856266833,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_191
  · exact prime_1033
  · exact prime_13640108067920568175723
  · exact prime_2734488127595793319170560907856266833

theorem prime_2129 : Nat.Prime 2129 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19

theorem prime_4259 : Nat.Prime 4259 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (2129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2129

theorem prime_59627 : Nat.Prime 59627 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (4259,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4259

theorem prime_691 : Nat.Prime 691 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

theorem prime_523 : Nat.Prime 523 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

theorem prime_1051 : Nat.Prime 1051 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (5,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_36278419 : Nat.Prime 36278419 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (523,1), (1051,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_523
  · exact prime_1051

theorem prime_145113677 : Nat.Prime 145113677 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (36278419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_36278419

theorem prime_1804923914527 : Nat.Prime 1804923914527 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (691,1), (145113677,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_691
  · exact prime_145113677

theorem prime_2888381 : Nat.Prime 2888381 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (11,1), (19,1), (691,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_691

theorem prime_207963433 : Nat.Prime 207963433 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (2888381,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2888381

theorem prime_24584552300028816451 : Nat.Prime 24584552300028816451 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5), (5,2), (19,1), (31,1), (16519,1), (207963433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_31
  · exact prime_16519
  · exact prime_207963433

theorem prime_97583 : Nat.Prime 97583 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (97,1), (503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_503

theorem prime_160621619 : Nat.Prime 160621619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (823,1), (97583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_823
  · exact prime_97583

theorem prime_964037143778767 : Nat.Prime 964037143778767 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (71,1), (73,1), (193,1), (160621619,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_73
  · exact prime_193
  · exact prime_160621619

theorem prime_1244086077897923698433 : Nat.Prime 1244086077897923698433 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (71,2), (964037143778767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_964037143778767

theorem prime_5941755108040483583716009 : Nat.Prime 5941755108040483583716009 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (199,1), (1244086077897923698433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_199
  · exact prime_1244086077897923698433

theorem prime_13658812865194719458678173652963888108643103227528571 : Nat.Prime 13658812865194719458678173652963888108643103227528571 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (7,3), (13,1), (233,1), (24584552300028816451,1), (5941755108040483583716009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_233
  · exact prime_24584552300028816451
  · exact prime_5941755108040483583716009

theorem prime_218541005843115511338850778447422209738289651640457137 : Nat.Prime 218541005843115511338850778447422209738289651640457137 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (13658812865194719458678173652963888108643103227528571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_13658812865194719458678173652963888108643103227528571

theorem prime_561089862628529469701880307617682175171538701774485416358584106265670728689 : Nat.Prime 561089862628529469701880307617682175171538701774485416358584106265670728689 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (7,1), (71,1), (59627,1), (1804923914527,1), (218541005843115511338850778447422209738289651640457137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_59627
  · exact prime_1804923914527
  · exact prime_218541005843115511338850778447422209738289651640457137

theorem prime_431 : Nat.Prime 431 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43

theorem prime_430139 : Nat.Prime 430139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (431,1), (499,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_431
  · exact prime_499

theorem prime_641 : Nat.Prime 641 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5

theorem prime_163 : Nat.Prime 163 := by decide +kernel

theorem prime_96497 : Nat.Prime 96497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (37,1), (163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_163

theorem prime_2894911 : Nat.Prime 2894911 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (96497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_96497

theorem prime_1406926747 : Nat.Prime 1406926747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,5), (2894911,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2894911

theorem prime_1181818467481 : Nat.Prime 1181818467481 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (5,1), (7,1), (1406926747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1406926747

theorem prime_1515091275310643 : Nat.Prime 1515091275310643 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (641,1), (1181818467481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_641
  · exact prime_1181818467481

theorem prime_252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (97,1), (430139,1), (1515091275310643,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_430139
  · exact prime_1515091275310643

theorem prime_9803 : Nat.Prime 9803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_29

theorem prime_2269 : Nat.Prime 2269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,4), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_63533 : Nat.Prime 63533 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (2269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2269

theorem prime_2491255997 : Nat.Prime 2491255997 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (9803,1), (63533,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_9803
  · exact prime_63533

theorem prime_36767 : Nat.Prime 36767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (31,1), (593,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_593

theorem prime_8423 : Nat.Prime 8423 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_4211

theorem prime_172186773197 : Nat.Prime 172186773197 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (139,1), (8423,1), (36767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_8423
  · exact prime_36767

theorem prime_12375752136761179 : Nat.Prime 12375752136761179 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (11,3), (172186773197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_172186773197

theorem prime_148509025641134149 : Nat.Prime 148509025641134149 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (12375752136761179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_12375752136761179

theorem prime_971851 : Nat.Prime 971851 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (11,1), (19,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_31

theorem prime_521 : Nat.Prime 521 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

theorem prime_953431 : Nat.Prime 953431 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (61,1), (521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_521

theorem prime_17161759 : Nat.Prime 17161759 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (953431,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_953431

theorem prime_161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,3), (113,1), (137,1), (2503,1), (971851,1), (17161759,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_113
  · exact prime_137
  · exact prime_2503
  · exact prime_971851
  · exact prime_17161759

theorem prime_302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (79,1), (2491255997,1), (148509025641134149,1), (161570233917996756046751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_2491255997
  · exact prime_148509025641134149
  · exact prime_161570233917996756046751

theorem prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (17,1), (37,1), (252859540275487731718277,1), (302231429220543108236732017630881391885393600268795969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37
  · exact prime_252859540275487731718277
  · exact prime_302231429220543108236732017630881391885393600268795969

end OMA.CunninghamPrimes

/- Verified source of numerical prime hints. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def certifiedHintTable : List {p : ℕ // p.Prime} := [
  ⟨17, OMA.CunninghamPrimes.prime_17⟩,
  ⟨29, OMA.CunninghamPrimes.prime_29⟩,
  ⟨37, OMA.CunninghamPrimes.prime_37⟩,
  ⟨53, OMA.CunninghamPrimes.prime_53⟩,
  ⟨97, OMA.CunninghamPrimes.prime_97⟩,
  ⟨109, OMA.CunninghamPrimes.prime_109⟩,
  ⟨113, OMA.CunninghamPrimes.prime_113⟩,
  ⟨137, OMA.CunninghamPrimes.prime_137⟩,
  ⟨149, OMA.CunninghamPrimes.prime_149⟩,
  ⟨157, OMA.CunninghamPrimes.prime_157⟩,
  ⟨173, OMA.CunninghamPrimes.prime_173⟩,
  ⟨193, OMA.CunninghamPrimes.prime_193⟩,
  ⟨197, OMA.CunninghamPrimes.prime_197⟩,
  ⟨229, OMA.CunninghamPrimes.prime_229⟩,
  ⟨241, OMA.CunninghamPrimes.prime_241⟩,
  ⟨257, OMA.CunninghamPrimes.prime_257⟩,
  ⟨269, OMA.CunninghamPrimes.prime_269⟩,
  ⟨277, OMA.CunninghamPrimes.prime_277⟩,
  ⟨293, OMA.CunninghamPrimes.prime_293⟩,
  ⟨317, by norm_num⟩,
  ⟨353, OMA.CunninghamPrimes.prime_353⟩,
  ⟨397, OMA.CunninghamPrimes.prime_397⟩,
  ⟨433, OMA.CunninghamPrimes.prime_433⟩,
  ⟨449, OMA.CunninghamPrimes.prime_449⟩,
  ⟨457, by norm_num⟩,
  ⟨569, OMA.CunninghamPrimes.prime_569⟩,
  ⟨577, OMA.CunninghamPrimes.prime_577⟩,
  ⟨593, OMA.CunninghamPrimes.prime_593⟩,
  ⟨641, OMA.CunninghamPrimes.prime_641⟩,
  ⟨673, OMA.CunninghamPrimes.prime_673⟩,
  ⟨733, OMA.CunninghamPrimes.prime_733⟩,
  ⟨769, OMA.CunninghamPrimes.prime_769⟩,
  ⟨809, by norm_num⟩,
  ⟨857, by norm_num⟩,
  ⟨953, OMA.CunninghamPrimes.prime_953⟩,
  ⟨977, by norm_num⟩,
  ⟨997, by norm_num⟩,
  ⟨1013, by norm_num⟩,
  ⟨1069, by norm_num⟩,
  ⟨1217, OMA.CunninghamPrimes.prime_1217⟩,
  ⟨1429, by norm_num⟩,
  ⟨1613, OMA.CunninghamPrimes.prime_1613⟩,
  ⟨1657, by norm_num⟩,
  ⟨1709, by norm_num⟩,
  ⟨2113, OMA.CunninghamPrimes.prime_2113⟩,
  ⟨2273, by norm_num⟩,
  ⟨2689, by norm_num⟩,
  ⟨3361, by norm_num⟩,
  ⟨3761, by norm_num⟩,
  ⟨5153, by norm_num⟩,
  ⟨5441, by norm_num⟩,
  ⟨5581, OMA.CunninghamPrimes.prime_5581⟩,
  ⟨5669, by norm_num⟩,
  ⟨8681, by norm_num⟩,
  ⟨8929, by norm_num⟩,
  ⟨9929, by norm_num⟩,
  ⟨10169, by norm_num⟩,
  ⟨13121, by norm_num⟩,
  ⟨14449, by norm_num⟩,
  ⟨26317, by norm_num⟩,
  ⟨27361, by norm_num⟩,
  ⟨30269, by norm_num⟩,
  ⟨38737, OMA.CunninghamPrimes.prime_38737⟩,
  ⟨41201, by norm_num⟩,
  ⟨49477, by norm_num⟩,
  ⟨58309, by norm_num⟩,
  ⟨59393, by norm_num⟩,
  ⟨61681, by norm_num⟩,
  ⟨65537, OMA.CunninghamPrimes.prime_65537⟩,
  ⟨75041, by norm_num⟩,
  ⟨80513, by norm_num⟩,
  ⟨101653, by norm_num⟩,
  ⟨148961, by norm_num⟩,
  ⟨181549, by norm_num⟩,
  ⟨229153, by norm_num⟩,
  ⟨246241, by norm_num⟩,
  ⟨274177, by norm_num⟩,
  ⟨279073, by norm_num⟩,
  ⟨290657, by norm_num⟩,
  ⟨312709, by norm_num⟩,
  ⟨354689, by norm_num⟩,
  ⟨383521, by norm_num⟩,
  ⟨384773, by norm_num⟩,
  ⟨414721, by norm_num⟩,
  ⟨500177, by norm_num⟩,
  ⟨525313, by norm_num⟩,
  ⟨843589, by norm_num⟩,
  ⟨858001, by norm_num⟩,
  ⟨1433633, by norm_num⟩,
  ⟨2362153, by norm_num⟩,
  ⟨3456749, by norm_num⟩,
  ⟨3602561, by norm_num⟩,
  ⟨4327489, by norm_num⟩,
  ⟨5304641, by norm_num⟩,
  ⟨6700417, by norm_num⟩,
  ⟨12112549, OMA.CunninghamPrimes.prime_12112549⟩,
  ⟨13063537, OMA.CunninghamPrimes.prime_13063537⟩,
  ⟨15152453, OMA.CunninghamPrimes.prime_15152453⟩,
  ⟨15358129, OMA.CunninghamPrimes.prime_15358129⟩,
  ⟨15790321, OMA.CunninghamPrimes.prime_15790321⟩,
  ⟨17325013, OMA.CunninghamPrimes.prime_17325013⟩,
  ⟨22253377, OMA.CunninghamPrimes.prime_22253377⟩,
  ⟨42875177, OMA.CunninghamPrimes.prime_42875177⟩,
  ⟨43249589, OMA.CunninghamPrimes.prime_43249589⟩,
  ⟨107367629, OMA.CunninghamPrimes.prime_107367629⟩,
  ⟨119782433, OMA.CunninghamPrimes.prime_119782433⟩,
  ⟨148587949, OMA.CunninghamPrimes.prime_148587949⟩,
  ⟨183076097, OMA.CunninghamPrimes.prime_183076097⟩,
  ⟨184481113, OMA.CunninghamPrimes.prime_184481113⟩,
  ⟨231769777, OMA.CunninghamPrimes.prime_231769777⟩,
  ⟨308761441, OMA.CunninghamPrimes.prime_308761441⟩,
  ⟨520379897, OMA.CunninghamPrimes.prime_520379897⟩,
  ⟨536903681, OMA.CunninghamPrimes.prime_536903681⟩,
  ⟨586477649, OMA.CunninghamPrimes.prime_586477649⟩,
  ⟨666184021, OMA.CunninghamPrimes.prime_666184021⟩,
  ⟨1198107457, OMA.CunninghamPrimes.prime_1198107457⟩,
  ⟨1692645313, OMA.CunninghamPrimes.prime_1692645313⟩,
  ⟨2559066073, OMA.CunninghamPrimes.prime_2559066073⟩,
  ⟨2931542417, OMA.CunninghamPrimes.prime_2931542417⟩,
  ⟨3770202641, OMA.CunninghamPrimes.prime_3770202641⟩,
  ⟨3855260977, OMA.CunninghamPrimes.prime_3855260977⟩,
  ⟨4278255361, OMA.CunninghamPrimes.prime_4278255361⟩,
  ⟨4562284561, OMA.CunninghamPrimes.prime_4562284561⟩,
  ⟨4999465853, OMA.CunninghamPrimes.prime_4999465853⟩,
  ⟨5585522857, OMA.CunninghamPrimes.prime_5585522857⟩,
  ⟨7484047069, OMA.CunninghamPrimes.prime_7484047069⟩,
  ⟨8562191377, OMA.CunninghamPrimes.prime_8562191377⟩,
  ⟨9491060093, OMA.CunninghamPrimes.prime_9491060093⟩,
  ⟨19707683773, OMA.CunninghamPrimes.prime_19707683773⟩,
  ⟨23592342593, OMA.CunninghamPrimes.prime_23592342593⟩,
  ⟨37831175201, OMA.CunninghamPrimes.prime_37831175201⟩,
  ⟨43717618369, OMA.CunninghamPrimes.prime_43717618369⟩,
  ⟨43872038849, OMA.CunninghamPrimes.prime_43872038849⟩,
  ⟨46202197673, OMA.CunninghamPrimes.prime_46202197673⟩,
  ⟨54410972897, OMA.CunninghamPrimes.prime_54410972897⟩,
  ⟨88959882481, OMA.CunninghamPrimes.prime_88959882481⟩,
  ⟨209957719973, OMA.CunninghamPrimes.prime_209957719973⟩,
  ⟨368140581013, OMA.CunninghamPrimes.prime_368140581013⟩,
  ⟨472287102421, OMA.CunninghamPrimes.prime_472287102421⟩,
  ⟨487824887233, OMA.CunninghamPrimes.prime_487824887233⟩,
  ⟨667055378149, OMA.CunninghamPrimes.prime_667055378149⟩,
  ⟨1759217765581, OMA.CunninghamPrimes.prime_1759217765581⟩,
  ⟨2368179743873, OMA.CunninghamPrimes.prime_2368179743873⟩,
  ⟨2879347902817, OMA.CunninghamPrimes.prime_2879347902817⟩,
  ⟨4981857697937, OMA.CunninghamPrimes.prime_4981857697937⟩,
  ⟨5218735279937, OMA.CunninghamPrimes.prime_5218735279937⟩,
  ⟨8174912477117, OMA.CunninghamPrimes.prime_8174912477117⟩,
  ⟨9739278030221, OMA.CunninghamPrimes.prime_9739278030221⟩,
  ⟨23528569104401, OMA.CunninghamPrimes.prime_23528569104401⟩,
  ⟨24517014940753, OMA.CunninghamPrimes.prime_24517014940753⟩,
  ⟨44479210368001, OMA.CunninghamPrimes.prime_44479210368001⟩,
  ⟨67280421310721, OMA.CunninghamPrimes.prime_67280421310721⟩,
  ⟨74323515777853, OMA.CunninghamPrimes.prime_74323515777853⟩,
  ⟨140737471578113, OMA.CunninghamPrimes.prime_140737471578113⟩,
  ⟨333808138537249, OMA.CunninghamPrimes.prime_333808138537249⟩,
  ⟨358429848460993, OMA.CunninghamPrimes.prime_358429848460993⟩,
  ⟨600503817460697, OMA.CunninghamPrimes.prime_600503817460697⟩,
  ⟨649301712182209, OMA.CunninghamPrimes.prime_649301712182209⟩,
  ⟨1238926361552897, OMA.CunninghamPrimes.prime_1238926361552897⟩,
  ⟨1801439824104653, OMA.CunninghamPrimes.prime_1801439824104653⟩,
  ⟨4501946625921233, OMA.CunninghamPrimes.prime_4501946625921233⟩,
  ⟨59649589127497217, OMA.CunninghamPrimes.prime_59649589127497217⟩,
  ⟨64082150767423457, OMA.CunninghamPrimes.prime_64082150767423457⟩,
  ⟨69394460463940481, OMA.CunninghamPrimes.prime_69394460463940481⟩,
  ⟨148067197374074653, OMA.CunninghamPrimes.prime_148067197374074653⟩,
  ⟨473000157711296729, OMA.CunninghamPrimes.prime_473000157711296729⟩,
  ⟨549675408461419937, OMA.CunninghamPrimes.prime_549675408461419937⟩,
  ⟨1746518852140345553, OMA.CunninghamPrimes.prime_1746518852140345553⟩,
  ⟨18446744069414584321, OMA.CunninghamPrimes.prime_18446744069414584321⟩,
  ⟨19602880710043505617, OMA.CunninghamPrimes.prime_19602880710043505617⟩,
  ⟨53425037363873248657, OMA.CunninghamPrimes.prime_53425037363873248657⟩,
  ⟨171857646012809566969, OMA.CunninghamPrimes.prime_171857646012809566969⟩,
  ⟨181352306852476069537, OMA.CunninghamPrimes.prime_181352306852476069537⟩,
  ⟨373200722470799764577, OMA.CunninghamPrimes.prime_373200722470799764577⟩,
  ⟨381364611866507317969, OMA.CunninghamPrimes.prime_381364611866507317969⟩,
  ⟨1141629180401976895873, OMA.CunninghamPrimes.prime_1141629180401976895873⟩,
  ⟨4889940029309876547089, OMA.CunninghamPrimes.prime_4889940029309876547089⟩,
  ⟨5704689200685129054721, OMA.CunninghamPrimes.prime_5704689200685129054721⟩,
  ⟨5770338946481798744593, OMA.CunninghamPrimes.prime_5770338946481798744593⟩,
  ⟨9444732965601851473921, OMA.CunninghamPrimes.prime_9444732965601851473921⟩,
  ⟨10920513604018498900801, OMA.CunninghamPrimes.prime_10920513604018498900801⟩,
  ⟨11699557817717358904481, OMA.CunninghamPrimes.prime_11699557817717358904481⟩,
  ⟨15079116213901326178369, OMA.CunninghamPrimes.prime_15079116213901326178369⟩,
  ⟨117070097457656623005977, OMA.CunninghamPrimes.prime_117070097457656623005977⟩,
  ⟨167773885276849215533569, OMA.CunninghamPrimes.prime_167773885276849215533569⟩,
  ⟨579017791994999956106149, OMA.CunninghamPrimes.prime_579017791994999956106149⟩,
  ⟨604462909806215075725313, OMA.CunninghamPrimes.prime_604462909806215075725313⟩,
  ⟨1425343275103126327372769, OMA.CunninghamPrimes.prime_1425343275103126327372769⟩,
  ⟨3970299567472902879791777, OMA.CunninghamPrimes.prime_3970299567472902879791777⟩,
  ⟨123794003928545064364330189, OMA.CunninghamPrimes.prime_123794003928545064364330189⟩,
  ⟨291280009243618888211558641, OMA.CunninghamPrimes.prime_291280009243618888211558641⟩,
  ⟨37866809061660057264219253397, OMA.CunninghamPrimes.prime_37866809061660057264219253397⟩,
  ⟨78919881726271091143763623681, OMA.CunninghamPrimes.prime_78919881726271091143763623681⟩,
  ⟨82280195167144119832390568177, OMA.CunninghamPrimes.prime_82280195167144119832390568177⟩,
  ⟨84159375948762099254554456081, OMA.CunninghamPrimes.prime_84159375948762099254554456081⟩,
  ⟨84179842077657862011867889681, OMA.CunninghamPrimes.prime_84179842077657862011867889681⟩,
  ⟨17631969887860014158574508770817, OMA.CunninghamPrimes.prime_17631969887860014158574508770817⟩,
  ⟨20946001591429012199281424246257, OMA.CunninghamPrimes.prime_20946001591429012199281424246257⟩,
  ⟨94455684953484563055991838558081, OMA.CunninghamPrimes.prime_94455684953484563055991838558081⟩,
  ⟨10384593717069655112945804582584321, OMA.CunninghamPrimes.prime_10384593717069655112945804582584321⟩,
  ⟨12243864122465612155106392056552353, OMA.CunninghamPrimes.prime_12243864122465612155106392056552353⟩,
  ⟨37414057161322375957408148834323969, OMA.CunninghamPrimes.prime_37414057161322375957408148834323969⟩,
  ⟨335631827046798245410603730138717057, OMA.CunninghamPrimes.prime_335631827046798245410603730138717057⟩,
  ⟨442499826945303593556473164314770689, OMA.CunninghamPrimes.prime_442499826945303593556473164314770689⟩,
  ⟨9200725871078697500072796227876997617, OMA.CunninghamPrimes.prime_9200725871078697500072796227876997617⟩,
  ⟨63406006407727721042109834220642811713, OMA.CunninghamPrimes.prime_63406006407727721042109834220642811713⟩,
  ⟨275509565477848842604777623828011666349761, OMA.CunninghamPrimes.prime_275509565477848842604777623828011666349761⟩,
  ⟨20988936657440586486151264256610222593863921, OMA.CunninghamPrimes.prime_20988936657440586486151264256610222593863921⟩,
  ⟨1113767094422199900605896348724787045161997478687751948513969, OMA.CunninghamPrimes.prime_1113767094422199900605896348724787045161997478687751948513969⟩,
  ⟨93461639715357977769163558199606896584051237541638188580280321, OMA.CunninghamPrimes.prime_93461639715357977769163558199606896584051237541638188580280321⟩,
  ⟨23877558370585153535255125267231814835993843079185883107034076803873, OMA.CunninghamPrimes.prime_23877558370585153535255125267231814835993843079185883107034076803873⟩,
  ⟨197107422273014301919781414466039325387889623676342705850752210599969, OMA.CunninghamPrimes.prime_197107422273014301919781414466039325387889623676342705850752210599969⟩,
  ⟨561089862628529469701880307617682175171538701774485416358584106265670728689, OMA.CunninghamPrimes.prime_561089862628529469701880307617682175171538701774485416358584106265670728689⟩,
  ⟨6152896135288560374679945371974689688835168151742564408104565373600581564260451457, OMA.CunninghamPrimes.prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457⟩]

def certifiedHintPrimes : List ℕ := certifiedHintTable.map Subtype.val

theorem certifiedHintPrimes_prime : primeList certifiedHintPrimes := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact q.property

end OMA.ComponentSearch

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

/- A verified rejection computation for an odd suffix, supplied with verified prime hints. -/
namespace OMA.ComponentSearch

def evenReject (guess : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, P, Q, _, _ => P != Q
  | k+1, lo, P, Q, used, hints =>
    if earlyEven (k+1) P Q used.prod then true
    else
      let F := forcedHints Q hints
      if k+1 < F.length || impossibleAt (k+1) lo P Q F 0 then true
      else match evenChoices (guess (k+1) lo P Q) (k+1) lo P Q F used with
        | none => false
        | some opts => opts.all fun x =>
          if fastUsable 0 lo used x then
            let g := (P*x).gcd (Q*(x+1))
            evenReject guess k (x+1) (P*x/g) (Q*(x+1)/g)
              (used++[x.minFac]) ((x+1).primeFactorsList++hints)
          else true

theorem evenReject_sound {guess : ℕ → ℕ → ℕ → ℕ → ℕ} {k lo P Q : ℕ}
    {used hints xs : List ℕ} (h : Tail k lo P Q used xs) (hQ : 0<Q) (hc : Q.Coprime P)
    (h2 : 2 ∈ used) (hu : primeList used) (hh : primeList hints)
    (hp : ∀ p, p.Prime → p ∣ P → p ∈ used) :
    evenReject guess k lo P Q used hints = false := by
  induction k generalizing lo P Q used hints xs with
  | zero =>
    have hx := List.length_eq_zero_iff.mp h.length_eq
    subst xs
    simpa [evenReject] using (by simpa using h.balance : Q=P).symm
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro he; have := h.length_eq; simp_all)
    unfold evenReject
    rw [earlyEven_false h hc hQ hu h2]
    simp only [Bool.false_eq_true,reduceIte]
    let F := forcedHints Q hints
    have hF : F.toFinset ⊆ bases (x::ys) := forcedHints_subset h hc hh
    have hn : F.Nodup := List.nodup_dedup _
    have hpr : primeList F := by
      intro p hm
      exact hh p (List.mem_filter.mp (List.mem_dedup.mp hm)).1
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
    have himp := impossibleAt_false_of_tail h hc hF h.floor 0 (by simp)
    change (if decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F 0 then _ else _) = false
    simp only [Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,reduceIte]
    split
    next => rfl
    next values hv =>
      apply Bool.eq_false_iff.mpr
      intro hall
      have hx := evenChoices_complete h hn hpr hF hc hQ hp hv
      have hr := List.all_eq_true.mp hall x hx
      have ⟨hpp,hlow,hbase⟩ := next_primepow h
      have hgud : fastUsable 0 lo used x = true := by
        rw [fastUsable_eq hu]
        exact decide_eq_true ⟨hlow,hpp,hbase,by simp⟩
      simp only [hgud,reduceIte] at hr
      let g := (P*x).gcd (Q*(x+1))
      have hpos := Nat.mul_pos hQ (Nat.succ_pos x)
      have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hpos
      have hP' : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      have hQ' : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      have hnext := tail_step h hg hP' hQ'
      have hqpos : 0 < Q*(x+1)/g := Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hg
      have hcop := (Nat.coprime_div_gcd_div_gcd hg).symm
      have hused : primeList (used++[x.minFac]) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact hu p hm
        · simpa only [List.mem_singleton.mp hm] using (Nat.minFac_prime (ne_of_gt hpp.one_lt))
      have hhints : primeList ((x+1).primeFactorsList++hints) := by
        intro p hm
        rcases List.mem_append.mp hm with hm|hm
        · exact Nat.prime_of_mem_primeFactorsList hm
        · exact hh p hm
      have hpr' (p : ℕ) (hpr : p.Prime) (hd : p ∣ P*x/g) : p ∈ used++[x.minFac] := by
        have hdiv := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        rcases hpr.dvd_mul.mp hdiv with hd|hd
        · simp [hp p hpr hd]
        · simp [base_of_dvd_component hpr hpp hd]
      have hrec := ih hnext hqpos hcop (List.mem_append_left _ h2) hused hhints hpr'
      exact Bool.noConfusion (hrec.symm.trans hr)

end OMA.ComponentSearch

/- Combine numerical branch verification with independent symbolic impossibility proofs. -/
namespace OMA.ComponentSearch

/-- Suffix invariant retaining the identity of the list of components. -/
def Tracks (minTwo k lo P Q : ℕ) (used hints xs : List ℕ) : Prop :=
  Tail k lo P Q used xs ∧ (∀ y ∈ xs, y.minFac = 2 → minTwo ≤ y) ∧
    ∀ p, p.Prime → p ∣ P → p ∈ hints

def ChildTracks (minTwo k P Q : ℕ) (used hints : List ℕ) (x : ℕ) (ys : List ℕ) : Prop :=
  let g := (P*x).gcd (Q*(x+1))
  Tracks minTwo k (x+1) (P*x/g) (Q*(x+1)/g) (used++[x.minFac]) (nextHints hints x) ys

theorem tracks_child_of_frontier {minTwo k lo P Q x : ℕ} {used hints ys values : List ℕ}
    (h0 : Tracks minTwo (k+1) lo P Q used hints (x::ys))
    (hw : frontier minTwo (k+1) lo P Q used hints = some values) :
    x ∈ values ∧ ChildTracks minTwo k P Q used hints x ys := by
  obtain ⟨h,h2,hp⟩ := h0
  unfold frontier at hw
  split at hw
  next => contradiction
  next ht =>
    push Not at ht
    have hQ : 0 < Q := Nat.pos_of_ne_zero ht.1
    have hlt := below_target h hQ
    simp only [not_le.mpr hlt, ↓reduceIte] at hw
    let F := (hintRequired Q used hints).dedup
    have hF : F.toFinset ⊆ bases (x::ys) := by
      intro p hm
      exact hintRequired_subset (hints := hints) h ht.2 ht.1 (by simpa [F] using hm)
    have hn : F.Nodup := List.nodup_dedup _
    have hcount := required_card_le hF
    rw [List.toFinset_card_of_nodup hn,h.length_eq] at hcount
    have hdis : F.any (· ∈ used) = false := by
      apply List.any_eq_false.mpr
      intro p hm
      simpa using disjoint_old hF h.distinct p (List.mem_toFinset.mpr hm)
    have himp := impossibleAt_false_of_tail h ht.2 hF h.floor minTwo h2
    change (if F.any (· ∈ used) || decide (k+1 < F.length) || impossibleAt (k+1) lo P Q F minTwo then _ else _) = some values at hw
    simp only [hdis, Nat.not_lt.mpr hcount,decide_false,Bool.false_or,himp,Bool.false_eq_true,
      ↓reduceIte] at hw
    change (nextValues minTwo (k+1) lo P Q F hints).map _ = some values at hw
    cases hc : nextValues minTwo (k+1) lo P Q F hints with
    | none => simp [hc] at hw
    | some opts =>
      simp only [hc,Option.map_some,Option.some.injEq] at hw
      have hx := nextValues_complete h hn hF ht.2 hQ hp h2 hc
      have ⟨hpp,hlow,hbase⟩ := next_primepow h
      refine ⟨?_, ?_⟩
      · rw [←hw]
        apply List.mem_filter.mpr
        exact ⟨hx,decide_eq_true ⟨hlow,hpp,hbase,h2 x List.mem_cons_self⟩⟩
      · let g := (P*x).gcd (Q*(x+1))
        have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hQ (by omega))
        have hhP : P*x = (P*x/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hhQ : Q*(x+1) = (Q*(x+1)/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        refine ⟨tail_step h hg hhP hhQ,fun y hy => h2 y (List.mem_cons_of_mem _ hy),?_⟩
        intro r hr hd
        have hdiv : r ∣ P*x := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        rcases hr.dvd_mul.mp hdiv with hd | hd
        · simp [nextHints,hp r hr hd]
        · simp [nextHints,base_of_dvd_component hr hpp hd]

theorem tracks_step {minTwo k lo P Q x : ℕ} {used hints ys skip : List ℕ}
    (h0 : Tracks minTwo (k+1) lo P Q used hints (x::ys))
    (hw : siblingsReject minTwo k lo P Q used hints skip = true) :
    x ∈ skip ∧ ChildTracks minTwo k P Q used hints x ys := by
  cases hf : frontier minTwo (k+1) lo P Q used hints with
  | none => simp [siblingsReject,hf] at hw
  | some values =>
    have ⟨hm,ht⟩ := tracks_child_of_frontier h0 hf
    refine ⟨?_,ht⟩
    by_contra hy
    simp only [siblingsReject,hf] at hw
    have hc : childReject minTwo k P Q used hints x = true := by
      simpa [hy] using List.all_eq_true.mp hw x hm
    obtain ⟨hl,h2,hp⟩ := ht
    have hz := reject_sound hl h2 hp
    exact Bool.noConfusion (hc.symm.trans hz)

theorem tracks_of_child_state {minTwo k P Q x lo' P' Q' : ℕ}
    {used hints used' hints' ys : List ℕ}
    (hn : childState P Q used hints x = (lo',P',Q',used',hints'))
    (hr : ChildTracks minTwo k P Q used hints x ys) :
    Tracks minTwo k lo' P' Q' used' hints' ys := by
  simp only [childState,Prod.mk.injEq] at hn
  rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact hr

end OMA.ComponentSearch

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

theorem tail_remove_reduced {k lo P Q z : ℕ} {used xs : List ℕ}
    (h : Tail (k+1) lo P Q used xs) (hz : z ∈ xs) (hq : 0<Q) :
    let g := (P*z).gcd (Q*(z+1))
    Tail k lo (P*z/g) (Q*(z+1)/g) (used++[z.minFac]) (xs.erase z) := by
  dsimp only
  apply tail_remove (g := (P*z).gcd (Q*(z+1))) h hz (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hq (Nat.succ_pos z)))
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

end OMA.ComponentSearch

/- Finite prefix verification. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_19_25_79 : reject 256 3 80 16511 16384 [3,7,11,13,19,5,79] [79,19,5,13,11,7,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_19_31_37 : reject 256 3 38 164021 163840 [3,7,11,13,19,31,37] [37,31,19,5,13,11,7,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_19_25 : reject 256 4 26 1045 1024 [3,7,11,13,19,5] [19,5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [79])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_25_79

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_19_31 : reject 256 4 32 84227 81920 [3,7,11,13,19,31] [31,19,5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [37])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_31_37

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_25_31 : reject 256 4 32 8525 8192 [3,7,11,13,5,31] [31,5,13,11,7,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_19 : reject 256 5 20 2717 2560 [3,7,11,13,19] [19,5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [25,31])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_25
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_31

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13_25 : reject 256 5 26 275 256 [3,7,11,13,5] [5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [31])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13_25_31

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11_13 : reject 256 6 14 143 128 [3,7,11,13] [13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [19,25])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_25

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_13_19 : reject 256 6 20 741 640 [3,7,13,19] [19,5,13,7,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_11 : reject 256 7 12 77 64 [3,7,11] [11,7,3,2] = true := by
  apply reject_of_selected (skip := [13])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7_13 : reject 256 7 14 39 32 [3,7,13] [13,7,3,2] = true := by
  apply reject_of_selected (skip := [19])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_13_19

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_7 : reject 256 8 8 21 16 [3,7] [7,3,2] = true := by
  apply reject_of_selected (skip := [11,13])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_7_11
    · exact childReject_of_state (by decide +kernel) part9_3_7_13

end OMA.ComponentSearch

/- The components 3, 5, and 7 must occur to the first power in the nine-odd-component case. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_first : siblingsReject 256 9 2 2 1 [] [2] [3] = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_second : siblingsReject 256 8 4 3 2 [3] [3,2] [5,7] = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_third : siblingsReject 256 7 6 5 4 [3,5] [5,3,2] [7] = true := by decide +kernel

theorem tracks_tail_after357 {xs : List ℕ} (h : Tracks 256 10 2 2 1 [] [2] xs) :
    ∃ ys, xs = 3 :: 5 :: 7 :: ys ∧ Tracks 256 7 8 35 32 [3,5,7] [7,5,3,2] ys := by
  obtain ⟨a,xs,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro hh; have := h.1.length_eq; simp_all)
  obtain ⟨ha,hx⟩ := tracks_step h other_first
  have ha3 : a = 3 := by simpa using ha
  subst a
  have h1 : Tracks 256 9 4 3 2 [3] [3,2] xs := tracks_of_child_state (by decide +kernel) hx
  obtain ⟨b,xs,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro hh; have := h1.1.length_eq; simp_all)
  obtain ⟨hb,hx⟩ := tracks_step h1 other_second
  have hb5 : b = 5 := by
    rcases (show b=5 ∨ b=7 by simpa using hb) with h5 | rfl
    · exact h5
    · have h7 : Tracks 256 8 8 21 16 [3,7] [7,3,2] xs :=
        tracks_of_child_state (by decide +kernel) hx
      have hf := reject_sound h7.1 h7.2.1 h7.2.2
      simp [part9_3_7] at hf
  subst b
  have h2 : Tracks 256 8 6 5 4 [3,5] [5,3,2] xs := tracks_of_child_state (by decide +kernel) hx
  obtain ⟨c,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
    intro hh; have := h2.1.length_eq; simp_all)
  obtain ⟨hc,hx⟩ := tracks_step h2 other_third
  have hc7 : c=7 := by simpa using hc
  subst c
  exact ⟨ys,rfl,tracks_of_child_state (by decide +kernel) hx⟩

theorem nine_forces_357 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) : ∃ ys, componentList n = 3 :: 5 :: 7 :: ys := by
  suffices ht : Tracks 256 10 2 2 1 [] [2] (componentList n) by
    obtain ⟨ys,he,_⟩ := tracks_tail_after357 ht
    exact ⟨ys,he⟩
  refine ⟨initial_tail h hc,fun x hx => ?_, ?_⟩
  · exact initial_two_floor h hc hx
  · intro p hp hd
    simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]

end OMA.ComponentSearch

/- Finite prefix verification. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_5_7_31_37_61 : reject 256 4 62 78995 77824 [3,5,7,31,37,61] [61,37,19,31,7,5,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_5_7_31_37_73 : reject 256 4 74 79205 77824 [3,5,7,31,37,73] [73,37,19,31,7,5,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_5_7_31_43_61 : reject 256 4 62 91805 90112 [3,5,7,31,43,61] [61,43,11,31,7,5,3,2] = true := by
  decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_5_7_31_37 : reject 256 5 38 40145 38912 [3,5,7,31,37] [37,19,31,7,5,3,2] = true := by
  apply reject_of_selected (skip := [61,73])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_37_61
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_37_73

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_5_7_31_43 : reject 256 5 44 46655 45056 [3,5,7,31,43] [43,11,31,7,5,3,2] = true := by
  apply reject_of_selected (skip := [61])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_5_7_31_43_61

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem part9_3_5_7_31 : reject 256 6 32 1085 1024 [3,5,7,31] [31,7,5,3,2] = true := by
  apply reject_of_selected (skip := [37,43])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_37
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_43

end OMA.ComponentSearch

/- Residual classification of the fourth prime-power component. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem other_fourth : siblingsReject 256 6 8 35 32 [3,5,7] [7,5,3,2] [13,19,31] = true := by decide +kernel

theorem nine_fourth_tail {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) :
    ∃ q ys, (q = 13 ∨ q = 19) ∧ componentList n = 3 :: 5 :: 7 :: q :: ys ∧
      ChildTracks 256 6 35 32 [3,5,7] [7,5,3,2] q ys := by
  have ht : Tracks 256 10 2 2 1 [] [2] (componentList n) := by
    refine ⟨initial_tail h hc,fun x hx => ?_, ?_⟩
    · exact initial_two_floor h hc hx
    · intro p hp hd
      simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]
  obtain ⟨ys,he,h3⟩ := tracks_tail_after357 ht
  obtain ⟨q,ys,rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro hh; have := h3.1.length_eq; simp_all)
  obtain ⟨hq,hnext⟩ := tracks_step h3 other_fourth
  refine ⟨q,ys,?_,he,hnext⟩
  rcases (show q=13 ∨ q=19 ∨ q=31 by simpa using hq) with (h13|h19|rfl)
  · exact Or.inl h13
  · exact Or.inr h19
  · have h31 : Tracks 256 6 32 1085 1024 [3,5,7,31] [31,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) hnext
    have hf := reject_sound h31.1 h31.2.1 h31.2.2
    simp [part9_3_5_7_31] at hf

theorem nine_forces_fourth {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) :
    ∃ q ys, (q = 13 ∨ q = 19) ∧ componentList n = 3 :: 5 :: 7 :: q :: ys := by
  obtain ⟨q,ys,hq,he,_⟩ := nine_fourth_tail h hc
  exact ⟨q,ys,hq,he⟩

end OMA.ComponentSearch

/- Explicit global component bounds for a fixed residual ratio and length. -/
namespace OMA.ComponentSearch

private theorem product_deficit (xs : List ℕ) (x : ℕ) (h : ∀ z ∈ xs, x ≤ z) :
    (x+1)*(xs.map (·+1)).prod ≤ (x+1)*xs.prod + xs.length*(xs.map (·+1)).prod := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    let A := zs.prod
    let B := (zs.map (·+1)).prod
    have hmul := Nat.mul_le_mul_left z ih'
    have hrest := Nat.mul_le_mul_right B (Nat.succ_le_succ hz)
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    change (x+1)*((z+1)*B) ≤ (x+1)*(z*A)+(zs.length+1)*((z+1)*B)
    change z*((x+1)*B) ≤ z*((x+1)*A+zs.length*B) at hmul
    nlinarith only [hmul,hrest,Nat.zero_le (zs.length*B)]

theorem smallest_le_denominator {k lo P Q x : ℕ} {used ys : List ℕ}
    (h : Tail k lo P Q used (x::ys)) (hq : 0 < Q) : x ≤ k*(Q+1) := by
  have hs := product_deficit (x::ys) x (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hh
    · rfl
    · exact ((List.pairwise_cons.mp h.ordered).1 z hh).le)
  let A := (x::ys).prod
  let B := ((x::ys).map (·+1)).prod
  have hb : 0 < B := List.prod_pos fun z hz => by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    omega
  have he : Q*B=P*A := h.balance
  rw [h.length_eq] at hs
  change (x+1)*B ≤ (x+1)*A+k*B at hs
  have hsP := Nat.mul_le_mul_left P hs
  have hsB : P*(x+1) ≤ Q*(x+1)+k*P := Nat.le_of_mul_le_mul_right
    (show (P*(x+1))*B ≤ (Q*(x+1)+k*P)*B by nlinarith only [hsP,congrArg (fun t => t*(x+1)) he]) hb
  have hlt := below_target h hq
  let d := P-Q
  have hPQ : d + Q = P := Nat.sub_add_cancel hlt.le
  have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
  have hQd := Nat.mul_le_mul_left (k*Q) hd
  apply Nat.le_of_mul_le_mul_right (c := d)
  · nlinarith only [hsB,congrArg (fun t => t*(x+1)) hPQ,congrArg (fun t => k*t) hPQ,hQd,Nat.zero_le d]
  · omega

/-- Upper bound for the largest component after k new components remain. -/
def residualCap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, R =>
    let u := (k+1)*(R+1)
    max u (residualCap k (R*(u+1)))

theorem residualCap_bound {k lo P Q R : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hq : 0 < Q) (hR : Q ≤ R) :
    ∀ y ∈ xs, y ≤ residualCap k R := by
  induction k generalizing lo P Q R used xs with
  | zero => have := List.length_eq_zero_iff.mp h.length_eq; subst xs; simp
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro he; have := h.length_eq; simp_all)
    have hx := (smallest_le_denominator h hq).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hR))
    have hn : Tail k (x+1) (P*x) (Q*(x+1)) (used++[x.minFac]) ys :=
      tail_step (g := 1) h (by decide) (by simp) (by simp)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hx.trans (le_max_left _ _)
    · exact (ih hn (by positivity) (Nat.mul_le_mul hR (Nat.succ_le_succ hx)) y hmem).trans (le_max_right _ _)

end OMA.ComponentSearch

/- A uniform explicit two-adic bound for either surviving component prefix. -/
namespace OMA.ComponentSearch

theorem nine_vtwo_cap {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.erase 2).card = 9) :
    ∃ q ys, componentList n = 3 :: 5 :: 7 :: q :: ys ∧
      ((q = 13 ∧ n.factorization 2 ≤ 264) ∨ (q = 19 ∧ n.factorization 2 ≤ 296)) := by
  obtain ⟨q,ys,hq,he,ht⟩ := nine_fourth_tail h hc
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have hm : 2 ^ n.factorization 2 ∈ componentList n :=
    mem_componentList.mpr ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩,rfl⟩
  have ha : 19 < 2 ^ n.factorization 2 := by
    have := lower_bound_two h hc
    exact lt_of_lt_of_le (by decide : 19 < 2^8) (Nat.pow_le_pow_right (by decide) this)
  have hy : 2 ^ n.factorization 2 ∈ ys := by
    rw [he] at hm
    simp only [List.mem_cons] at hm
    rcases hm with h3|h5|h7|hq'|hy <;> first | exact hy | omega
  refine ⟨q,ys,he,?_⟩
  rcases hq with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    have hn : Tracks 256 6 14 65 64 [3,5,7,13] [13,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hb := residualCap_bound hn.1 (by decide) (Nat.le_refl 64) _ hy
    have hu : residualCap 6 64 < 2^265 := by decide +kernel
    have hv := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hb.trans_lt hu)
    omega
  · right
    refine ⟨rfl,?_⟩
    have hn : Tracks 256 6 20 133 128 [3,5,7,19] [19,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hb := residualCap_bound hn.1 (by decide) (Nat.le_refl 128) _ hy
    have hu : residualCap 6 128 < 2^297 := by decide +kernel
    have hv := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hb.trans_lt hu)
    omega

end OMA.ComponentSearch

/- Verify the remaining odd suffix after inserting its even component at any position. -/
namespace OMA.ComponentSearch

def seedReject (guess : ℕ → ℕ → ℕ → ℕ → ℕ) (q P Q a : ℕ) (hints : List ℕ) : Bool :=
  let z := 2^a
  let g := (P*z).gcd (Q*(z+1))
  evenReject guess 5 (q+1) (P*z/g) (Q*(z+1)/g) [3,5,7,q,2] hints

theorem seedReject_false {guess : ℕ → ℕ → ℕ → ℕ → ℕ} {q P Q a : ℕ} {xs hints : List ℕ}
    (ht : Tail 6 (q+1) P Q [3,5,7,q] xs) (hz : 2^a ∈ xs) (ha : 0<a)
    (hQ : 0<Q) (hq : q.Prime) (hh : primeList hints)
    (hP : ∀ p, p.Prime → p ∣ P → p ∈ [3,5,7,q]) :
    seedReject guess q P Q a hints = false := by
  let z := 2^a
  let g := (P*z).gcd (Q*(z+1))
  have hpos := Nat.mul_pos hQ (Nat.succ_pos z)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hpos
  have hbase : z.minFac=2 := Nat.prime_two.pow_minFac ha.ne'
  have hn : Tail 5 (q+1) (P*z/g) (Q*(z+1)/g) [3,5,7,q,2] (xs.erase z) := by
    simpa only [hbase,List.cons_append,List.nil_append] using tail_remove_reduced ht (show z∈xs from hz) hQ
  have hused : primeList [3,5,7,q,2] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> first | exact hq | decide
  apply evenReject_sound (xs := xs.erase z) hn
    (Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hg)
    (Nat.coprime_div_gcd_div_gcd hg).symm (by simp) hused hh
  intro p hp hd
  have hdiv := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  rcases hp.dvd_mul.mp hdiv with h1|h2
  · exact List.mem_append_left [2] (hP p hp h1)
  · have : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    simp [this]

end OMA.ComponentSearch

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

def seedCheck (guess : ℕ → ℕ → ℕ → ℕ → ℕ) (q P Q a : ℕ) (hs : List ℕ × List ℕ) : Bool :=
  let z := 2^a
  let g := (P*z).gcd (Q*(z+1))
  blockOverflow 5 (Q*(z+1)/g) hs.2 || seedReject guess q P Q a hs.1

theorem seedCheck_false {guess : ℕ → ℕ → ℕ → ℕ → ℕ} {q P Q a : ℕ} {xs : List ℕ}
    {hs : List ℕ × List ℕ}
    (ht : Tail 6 (q+1) P Q [3,5,7,q] xs) (hz : 2^a ∈ xs) (ha : 0<a)
    (hQ : 0<Q) (hq : q.Prime) (hh : primeList hs.1)
    (hP : ∀ p, p.Prime → p ∣ P → p ∈ [3,5,7,q]) :
    seedCheck guess q P Q a hs = false := by
  have hn := tail_remove_reduced ht hz hQ
  have hg := Nat.gcd_pos_of_pos_right (P*2^a) (Nat.mul_pos hQ (Nat.succ_pos (2^a)))
  have hb := blockOverflow_false (ds := hs.2) hn (Nat.coprime_div_gcd_div_gcd hg).symm
  simpa only [seedCheck,hb,Bool.false_or] using seedReject_false ht hz ha hQ hq hh hP

end OMA.ComponentSearch

/- Arithmetic data for the candidate even exponents. -/
namespace OMA.ComponentSearch

def data13 : ℕ → List ℕ × List ℕ
  | 12 => ([17,241], [])
  | 14 => ([29,113], [])
  | 16 => ([65537], [])
  | 18 => ([37,109], [])
  | 20 => ([17,61681], [])
  | 22 => ([397,2113], [])
  | 24 => ([97,257,673], [])
  | 26 => ([53,157,1613], [])
  | 28 => ([17,15790321], [])
  | 32 => ([641,6700417], [])
  | 34 => ([137,953,26317], [])
  | 36 => ([17,241,433,38737], [])
  | 38 => ([229,457,525313], [])
  | 40 => ([257,4278255361], [])
  | 42 => ([29,113,1429,14449], [])
  | 44 => ([17,353,2931542417], [])
  | 46 => ([277,1013,1657,30269], [])
  | 48 => ([193,65537,22253377], [])
  | 52 => ([17,858001,308761441], [])
  | 54 => ([37,109,246241,279073], [])
  | 56 => ([257,5153,54410972897], [])
  | 58 => ([107367629,536903681], [])
  | 60 => ([17,241,61681,4562284561], [])
  | 62 => ([5581,8681,49477,384773], [])
  | 64 => ([274177,67280421310721], [])
  | 66 => ([397,2113,312709,4327489], [])
  | 68 => ([17,354689,2879347902817], [])
  | 72 => ([97,257,577,673,487824887233], [])
  | 74 => ([149,593,184481113,231769777], [])
  | 76 => ([17,1217,148961,24517014940753], [])
  | 80 => ([65537,414721,44479210368001], [])
  | 82 => ([10169,181549,12112549,43249589], [])
  | 84 => ([17,241,3361,15790321,88959882481], [])
  | 86 => ([173,101653,500177,1759217765581], [])
  | 88 => ([257,229153,119782433,43872038849], [])
  | 92 => ([17,291280009243618888211558641], [])
  | 94 => ([3761,7484047069,140737471578113], [])
  | 96 => ([641,6700417,18446744069414584321], [])
  | 98 => ([29,113,197,19707683773,4981857697937], [])
  | 100 => ([], [17,401,61681,340801,2787601,3173389601])
  | 102 => ([], [137,409,953,3061,13669,26317])
  | 104 => ([257,78919881726271091143763623681], [])
  | 106 => ([15358129,586477649,1801439824104653], [])
  | 108 => ([], [17,241,433,38737,33975937,138991501037953])
  | 112 => ([449,2689,65537,183076097,358429848460993], [])
  | 114 => ([], [229,457,131101,160969,525313,275415303169])
  | 116 => ([17,59393,82280195167144119832390568177], [])
  | 118 => ([], [1181,3541,157649,174877,5521693,104399276341])
  | 120 => ([], [97,257,673,394783681,4278255361,46908728641])
  | 122 => ([733,1709,3456749,368140581013,667055378149], [])
  | 124 => ([17,290657,3770202641,1141629180401976895873], [])
  | 126 => ([], [29,37,109,113,1429,14449])
  | 128 => ([59649589127497217,5704689200685129054721], [])
  | 132 => ([], [17,241,353,7393,1761345169,2931542417])
  | 134 => ([269,15152453,42875177,2559066073,9739278030221], [])
  | 136 => ([257,383521,2368179743873,373200722470799764577], [])
  | 138 => ([], [277,1013,1657,30269,5415624023749,70334392823809])
  | 140 => ([17,61681,15790321,84179842077657862011867889681], [])
  | 142 => ([569,148587949,4999465853,5585522857,472287102421], [])
  | 144 => ([], [193,1153,6337,65537,22253377,38941695937])
  | 146 => ([293,9929,649301712182209,9444732965601851473921], [])
  | 148 => ([17,20988936657440586486151264256610222593863921], [])
  | 152 => ([257,27361,69394460463940481,11699557817717358904481], [])
  | 154 => ([], [29,113,397,2113,8317,869467061])
  | 156 => ([17,241,858001,308761441,84159375948762099254554456081], [])
  | 158 => ([317,381364611866507317969,604462909806215075725313], [])
  | 160 => ([641,3602561,6700417,94455684953484563055991838558081], [])
  | 162 => ([], [37,109,246241,279073,3618757,106979941])
  | 164 => ([17,13121,8562191377,12243864122465612155106392056552353], [])
  | 166 => ([997,13063537,46202197673,209957719973,148067197374074653], [])
  | 168 => ([], [97,257,673,2017,5153,25629623713])
  | 172 => ([17,3855260977,64082150767423457,1425343275103126327372769], [])
  | 174 => ([], [349,29581,107367629,536903681,27920807689,22170214192500421])
  | 176 => ([65537,5304641,275509565477848842604777623828011666349761], [])
  | 178 => ([1069,579017791994999956106149,123794003928545064364330189], [])
  | 180 => ([], [17,241,433,38737,61681,4562284561])
  | 182 => ([], [29,53,113,157,1093,1613])
  | 184 => ([257,43717618369,549675408461419937,3970299567472902879791777], [])
  | 186 => ([], [373,5581,8681,49477,384773,951088215727633])
  | 188 => ([17,1198107457,23592342593,4501946625921233,181352306852476069537], [])
  | 192 => ([769,274177,67280421310721,442499826945303593556473164314770689], [])
  | 194 => ([], [389,3881,4657,5821,3555339061,4959325597])
  | 196 => ([], [17,7057,273617,1007441,15790321,375327457])
  | 198 => ([], [37,109,397,2113,42373,235621])
  | 200 => ([], [257,1601,25601,82471201,4278255361,432363203127002885506543172618401])
  | 202 => ([809,9491060093,5218735279937,600503817460697,53425037363873248657], [])
  | 204 => ([], [17,241,8161,354689,40932193,1467129352609])
  | 206 => ([41201,17325013,520379897,473000157711296729,117070097457656623005977], [])
  | 208 => ([], [65537,928513,18558466369,23877647873,21316654212673,715668470267111297])
  | 212 => ([17,1692645313,10920513604018498900801,20946001591429012199281424246257], [])
  | 214 => ([857,843589,8174912477117,23528569104401,37866809061660057264219253397], [])
  | 216 => ([], [97,257,577,673,209924353,4261383649])
  | 218 => ([5669,666184021,74323515777853,1746518852140345553,171857646012809566969], [])
  | 220 => ([], [17,353,61681,109121,148721,2931542417])
  | 222 => ([], [149,593,3109,184481113,231769777,1398316729])
  | 224 => ([641,6700417,167773885276849215533569,37414057161322375957408148834323969], [])
  | 226 => ([58309,2362153,15079116213901326178369,10384593717069655112945804582584321], [])
  | 228 => ([], [17,241,1217,90289,148961,9036489073])
  | 232 => ([], [257,929,5569,8353,39594977,15694604006012505869851221169365594050637743819041])
  | 236 => ([], [17,1889,11329,84961,765373489,4667813439458532797392797231517680422795032583489])
  | 238 => ([], [29,113,137,953,2381,9521])
  | 240 => ([], [193,23041,65537,414721,22253377,44479210368001])
  | 242 => ([], [397,2113,3389,91961,4036962584010807014809213,1339272539833668386958920468400193])
  | 244 => ([17,977,37831175201,4889940029309876547089,9200725871078697500072796227876997617], [])
  | 246 => ([], [2953,10169,181549,12112549,43249589,802333429])
  | 248 => ([257,8929,197107422273014301919781414466039325387889623676342705850752210599969], [])
  | 252 => ([], [17,241,433,1009,3361,21169])
  | 254 => ([], [509,18797,26417,72118729,140385293,2792688414613])
  | 256 => ([1238926361552897,93461639715357977769163558199606896584051237541638188580280321], [])
  | 258 => ([], [173,17029,46957,101653,500177,1759217765581])
  | 260 => ([], [17,42641,61681,858001,5746001,308761441])
  | 262 => ([], [269665073,642811237,2745098189,810791440841,12450751815271172041,308544695409769427309])
  | 264 => ([], [97,257,673,229153,119782433,43872038849])
  | _ => ([],[])

def data19 : ℕ → List ℕ × List ℕ
  | 12 => ([17,241], [])
  | 16 => ([65537], [])
  | 20 => ([17,61681], [])
  | 24 => ([97,257,673], [])
  | 28 => ([17,15790321], [])
  | 32 => ([641,6700417], [])
  | 36 => ([17,241,433,38737], [])
  | 40 => ([257,4278255361], [])
  | 44 => ([17,353,2931542417], [])
  | 48 => ([193,65537,22253377], [])
  | 52 => ([17,858001,308761441], [])
  | 56 => ([257,5153,54410972897], [])
  | 60 => ([17,241,61681,4562284561], [])
  | 64 => ([274177,67280421310721], [])
  | 68 => ([17,354689,2879347902817], [])
  | 72 => ([97,257,577,673,487824887233], [])
  | 76 => ([17,1217,148961,24517014940753], [])
  | 80 => ([65537,414721,44479210368001], [])
  | 84 => ([17,241,3361,15790321,88959882481], [])
  | 88 => ([257,229153,119782433,43872038849], [])
  | 92 => ([17,291280009243618888211558641], [])
  | 96 => ([641,6700417,18446744069414584321], [])
  | 100 => ([], [17,401,61681,340801,2787601,3173389601])
  | 104 => ([257,78919881726271091143763623681], [])
  | 108 => ([], [17,241,433,38737,33975937,138991501037953])
  | 112 => ([449,2689,65537,183076097,358429848460993], [])
  | 116 => ([17,59393,82280195167144119832390568177], [])
  | 120 => ([], [97,257,673,394783681,4278255361,46908728641])
  | 124 => ([17,290657,3770202641,1141629180401976895873], [])
  | 128 => ([59649589127497217,5704689200685129054721], [])
  | 132 => ([], [17,241,353,7393,1761345169,2931542417])
  | 136 => ([257,383521,2368179743873,373200722470799764577], [])
  | 140 => ([17,61681,15790321,84179842077657862011867889681], [])
  | 144 => ([], [193,1153,6337,65537,22253377,38941695937])
  | 148 => ([17,20988936657440586486151264256610222593863921], [])
  | 152 => ([257,27361,69394460463940481,11699557817717358904481], [])
  | 156 => ([17,241,858001,308761441,84159375948762099254554456081], [])
  | 160 => ([641,3602561,6700417,94455684953484563055991838558081], [])
  | 164 => ([17,13121,8562191377,12243864122465612155106392056552353], [])
  | 168 => ([], [97,257,673,2017,5153,25629623713])
  | 172 => ([17,3855260977,64082150767423457,1425343275103126327372769], [])
  | 176 => ([65537,5304641,275509565477848842604777623828011666349761], [])
  | 180 => ([], [17,241,433,38737,61681,4562284561])
  | 184 => ([257,43717618369,549675408461419937,3970299567472902879791777], [])
  | 188 => ([17,1198107457,23592342593,4501946625921233,181352306852476069537], [])
  | 192 => ([769,274177,67280421310721,442499826945303593556473164314770689], [])
  | 196 => ([], [17,7057,273617,1007441,15790321,375327457])
  | 200 => ([], [257,1601,25601,82471201,4278255361,432363203127002885506543172618401])
  | 204 => ([], [17,241,8161,354689,40932193,1467129352609])
  | 208 => ([], [65537,928513,18558466369,23877647873,21316654212673,715668470267111297])
  | 212 => ([17,1692645313,10920513604018498900801,20946001591429012199281424246257], [])
  | 216 => ([], [97,257,577,673,209924353,4261383649])
  | 220 => ([], [17,353,61681,109121,148721,2931542417])
  | 224 => ([641,6700417,167773885276849215533569,37414057161322375957408148834323969], [])
  | 228 => ([], [17,241,1217,90289,148961,9036489073])
  | 232 => ([], [257,929,5569,8353,39594977,15694604006012505869851221169365594050637743819041])
  | 236 => ([], [17,1889,11329,84961,765373489,4667813439458532797392797231517680422795032583489])
  | 240 => ([], [193,23041,65537,414721,22253377,44479210368001])
  | 244 => ([17,977,37831175201,4889940029309876547089,9200725871078697500072796227876997617], [])
  | 248 => ([257,8929,197107422273014301919781414466039325387889623676342705850752210599969], [])
  | 252 => ([], [17,241,433,1009,3361,21169])
  | 256 => ([1238926361552897,93461639715357977769163558199606896584051237541638188580280321], [])
  | 260 => ([], [17,42641,61681,858001,5746001,308761441])
  | 264 => ([], [97,257,673,229153,119782433,43872038849])
  | 268 => ([17,75041,333808138537249,1113767094422199900605896348724787045161997478687751948513969], [])
  | 272 => ([5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713], [])
  | 276 => ([17,241,5770338946481798744593,291280009243618888211558641,17631969887860014158574508770817], [])
  | 280 => ([], [257,4481,5153,557761,736961,4278255361])
  | 284 => ([17,2273,1433633,561089862628529469701880307617682175171538701774485416358584106265670728689], [])
  | 288 => ([], [641,3457,816769,6700417,18446744069414584321,1562985901350085709953])
  | 292 => ([17,19602880710043505617,23877558370585153535255125267231814835993843079185883107034076803873], [])
  | 296 => ([257,80513,6152896135288560374679945371974689688835168151742564408104565373600581564260451457], [])
  | _ => ([],[])

end OMA.ComponentSearch

/- Joins independently checked finite intervals without evaluating their interiors again. -/
namespace OMA.ComponentSearch

def standardGuess (k _ P Q : ℕ) := upper k P Q + 1

def RangeChecked (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → f a = true

theorem rangeChecked_of_all {f : ℕ → Bool} {lo hi : ℕ}
    (ha : (List.range' lo (hi-lo)).all f = true) : RangeChecked f lo hi := by
  intro a h1 h2
  exact List.all_eq_true.mp ha a (List.mem_range'_1.mpr ⟨h1,by omega⟩)

theorem rangeChecked_join {f : ℕ → Bool} {lo mid hi : ℕ}
    (a : RangeChecked f lo mid) (b : RangeChecked f mid hi) : RangeChecked f lo hi := by
  intro x h1 h2
  by_cases hx : x < mid
  · exact a x h1 hx
  · exact b x (by omega) h2

def check19 (a : ℕ) := seedCheck standardGuess 19 133 128 a (data19 a)
def check13 (a : ℕ) := seedCheck standardGuess 13 65 64 a (data13 a)

end OMA.ComponentSearch

/- Every numerical prime hint used in the residual computations is certified. -/
namespace OMA.ComponentSearch

def knownHints (hs : List ℕ × List ℕ) := hs.1.all fun p => decide (p ∈ certifiedHintPrimes)

theorem primeList_of_knownHints {hs : List ℕ × List ℕ} (hh : knownHints hs = true) :
    primeList hs.1 := by
  intro p hp
  exact certifiedHintPrimes_prime p (of_decide_eq_true (List.all_eq_true.mp hh p hp))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem known13_range : RangeChecked (fun a => knownHints (data13 a)) 8 265 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem known19_range : RangeChecked (fun a => knownHints (data19 a)) 8 297 :=
  rangeChecked_of_all (by decide +kernel)

end OMA.ComponentSearch

/- Disjoint arithmetic checks for fixed even exponents. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_8_12 : RangeChecked check13 8 12 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_12_13 : RangeChecked check13 12 13 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_13_16 : RangeChecked check13 13 16 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_16_17 : RangeChecked check13 16 17 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_17_18 : RangeChecked check13 17 18 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_18_19 : RangeChecked check13 18 19 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_19_20 : RangeChecked check13 19 20 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_20_21 : RangeChecked check13 20 21 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_21_24 : RangeChecked check13 21 24 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_24_28 : RangeChecked check13 24 28 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_28_29 : RangeChecked check13 28 29 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_29_32 : RangeChecked check13 29 32 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_32_33 : RangeChecked check13 32 33 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_33_40 : RangeChecked check13 33 40 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_40_41 : RangeChecked check13 40 41 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_41_56 : RangeChecked check13 41 56 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_56_64 : RangeChecked check13 56 64 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_64_65 : RangeChecked check13 64 65 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_65_92 : RangeChecked check13 65 92 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_92_93 : RangeChecked check13 92 93 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_93_104 : RangeChecked check13 93 104 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_104_105 : RangeChecked check13 104 105 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_105_128 : RangeChecked check13 105 128 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_128_129 : RangeChecked check13 128 129 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_129_148 : RangeChecked check13 129 148 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_148_149 : RangeChecked check13 148 149 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_149_232 : RangeChecked check13 149 232 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_232_256 : RangeChecked check13 232 256 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_256_257 : RangeChecked check13 256 257 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks13_257_265 : RangeChecked check13 257 265 :=
  rangeChecked_of_all (by decide +kernel)

theorem checks13_all : RangeChecked check13 8 265 :=
  (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join checks13_8_12 checks13_12_13) (rangeChecked_join checks13_13_16 checks13_16_17)) (rangeChecked_join (rangeChecked_join checks13_17_18 checks13_18_19) (rangeChecked_join checks13_19_20 checks13_20_21))) (rangeChecked_join (rangeChecked_join (rangeChecked_join checks13_21_24 checks13_24_28) (rangeChecked_join checks13_28_29 checks13_29_32)) (rangeChecked_join (rangeChecked_join checks13_32_33 checks13_33_40) (rangeChecked_join checks13_40_41 checks13_41_56)))) (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join checks13_56_64 checks13_64_65) (rangeChecked_join checks13_65_92 checks13_92_93)) (rangeChecked_join (rangeChecked_join checks13_93_104 checks13_104_105) (rangeChecked_join checks13_105_128 checks13_128_129))) (rangeChecked_join (rangeChecked_join (rangeChecked_join checks13_129_148 checks13_148_149) (rangeChecked_join checks13_149_232 checks13_232_256)) (rangeChecked_join checks13_256_257 checks13_257_265))))

end OMA.ComponentSearch

/- Disjoint arithmetic checks for fixed even exponents. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_8_16 : RangeChecked check19 8 16 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_16_17 : RangeChecked check19 16 17 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_17_23 : RangeChecked check19 17 23 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_23_28 : RangeChecked check19 23 28 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_28_32 : RangeChecked check19 28 32 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_32_40 : RangeChecked check19 32 40 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_40_44 : RangeChecked check19 40 44 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_44_64 : RangeChecked check19 44 64 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_64_82 : RangeChecked check19 64 82 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_82_92 : RangeChecked check19 82 92 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_92_96 : RangeChecked check19 92 96 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_96_104 : RangeChecked check19 96 104 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_104_116 : RangeChecked check19 104 116 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_116_145 : RangeChecked check19 116 145 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_145_150 : RangeChecked check19 145 150 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_150_256 : RangeChecked check19 150 256 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_256_292 : RangeChecked check19 256 292 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_292_297 : RangeChecked check19 292 297 :=
  rangeChecked_of_all (by decide +kernel)

theorem checks19_all : RangeChecked check19 8 297 :=
  (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join checks19_8_16 checks19_16_17) (rangeChecked_join checks19_17_23 checks19_23_28)) (rangeChecked_join (rangeChecked_join checks19_28_32 checks19_32_40) (rangeChecked_join checks19_40_44 checks19_44_64))) (rangeChecked_join (rangeChecked_join (rangeChecked_join checks19_64_82 checks19_82_92) (rangeChecked_join checks19_92_96 checks19_96_104)) (rangeChecked_join (rangeChecked_join checks19_104_116 checks19_116_145) (rangeChecked_join checks19_145_150 checks19_150_256)))) (rangeChecked_join checks19_256_292 checks19_292_297))

end OMA.ComponentSearch

/- Finite certificate interface for the two surviving nine-component prefixes. -/
namespace OMA.ComponentSearch

def seedObstructions (q P Q upper : ℕ) : Prop :=
  ∀ a, 8 ≤ a → a ≤ upper →
    ∃ (hs : List ℕ × List ℕ) (guess : ℕ → ℕ → ℕ → ℕ → ℕ),
      primeList hs.1 ∧ seedCheck guess q P Q a hs = true

theorem no_nine_of_seedObstructions (h13 : seedObstructions 13 65 64 264)
    (h19 : seedObstructions 19 133 128 296) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≠ 9 := by
  intro hc
  obtain ⟨q,ys,hq,he,ht⟩ := nine_fourth_tail h hc
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  let a := n.factorization 2
  have ha : 8 ≤ a := lower_bound_two h hc
  have hm : 2^a ∈ componentList n :=
    mem_componentList.mpr ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩,rfl⟩
  have hbig : 19 < 2^a := lt_of_lt_of_le (by decide : 19 < 2^8) (Nat.pow_le_pow_right (by decide) ha)
  have hz : 2^a ∈ ys := by
    rw [he] at hm
    simp only [List.mem_cons] at hm
    rcases hm with h3|h5|h7|hq'|hy <;> first | exact hy | omega
  obtain ⟨q',zs,hh,hcap⟩ := nine_vtwo_cap h hc
  rw [he] at hh
  simp only [List.cons.injEq,true_and] at hh
  obtain ⟨rfl,rfl⟩ := hh
  rcases hq with rfl|rfl
  · have hn : Tracks 256 6 14 65 64 [3,5,7,13] [13,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hbound : a≤264 := by simpa [a] using hcap
    obtain ⟨hs,guess,hprime,hcheck⟩ := h13 a ha hbound
    have hP (p : ℕ) (hp : p.Prime) (hd : p ∣ 65) : p ∈ [3,5,7,13] := by
      change p ∣ 5*13 at hd
      rcases hp.dvd_mul.mp hd with hs|hs
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hs]
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hs]
    have hf := seedCheck_false (guess := guess) hn.1 hz (by omega) (by decide) (by decide) hprime hP
    exact Bool.noConfusion (hcheck.symm.trans hf)
  · have hn : Tracks 256 6 20 133 128 [3,5,7,19] [19,7,5,3,2] ys :=
      tracks_of_child_state (by decide +kernel) ht
    have hbound : a≤296 := by simpa [a] using hcap
    obtain ⟨hs,guess,hprime,hcheck⟩ := h19 a ha hbound
    have hP (p : ℕ) (hp : p.Prime) (hd : p ∣ 133) : p ∈ [3,5,7,19] := by
      change p ∣ 7*19 at hd
      rcases hp.dvd_mul.mp hd with hs|hs
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hs]
      · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp hs]
    have hf := seedCheck_false (guess := guess) hn.1 hz (by omega) (by decide) (by decide) hprime hP
    exact Bool.noConfusion (hcheck.symm.trans hf)

end OMA.ComponentSearch

/- Unitary perfect numbers cannot have exactly nine distinct odd prime divisors. -/
namespace OMA.ComponentSearch

theorem no_nine_odd_prime_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≠ 9 := by
  apply no_nine_of_seedObstructions _ _ hn
  · intro a hlo hhi
    exact ⟨data13 a,standardGuess,primeList_of_knownHints (known13_range a hlo (by omega)),
      checks13_all a hlo (by omega)⟩
  · intro a hlo hhi
    exact ⟨data19 a,standardGuess,primeList_of_knownHints (known19_range a hlo (by omega)),
      checks19_all a hlo (by omega)⟩

end OMA.ComponentSearch

#print axioms OMA.ComponentSearch.no_nine_odd_prime_divisors
