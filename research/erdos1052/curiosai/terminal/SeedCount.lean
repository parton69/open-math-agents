import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Terminal source multiplicity for the exceptional repeated prime 257 in Erdős #1052.
Human: parton69, CurioSAI Lab. Agent: Codex. Model: gpt-6.2-astra.
This uses the existing factor-balance consequences facts and S_sq and the plus-power quotient
identity exists_quot_mod from the imported merged reduction. Primitive power multiplicity,
the simultaneous seed accounting, and the independent proof of the residual root are new.
The choice E may be any positive divisor of e with e/E odd. In particular take E to be
the largest power of two dividing e, and u=a/8, v=e/E. Then Ω counts prime factors with
multiplicity. A terminal is a simple prime that divides no simple component successor r+1.
-/

namespace OMA.UnitaryMultiplicity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

theorem growth (x : ℕ) (hx : 3≤x) (k : ℕ) : (k+3)*(x+1) < x^(k+3)+1 := by
  induction k with
  | zero =>
    have h9 : 9 ≤ x^2 := by nlinarith [Nat.mul_le_mul hx hx]
    have h9x := Nat.mul_le_mul_right x h9
    norm_num at h9x ⊢
    nlinarith
  | succ k ih =>
    have hx' : x≤x^(k+3) := by
      calc x = x^1 := (pow_one _).symm
           _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have hp : x^(k+3)*3 ≤ x^(k+3)*x := Nat.mul_le_mul_left _ hx
    rw [show k+1+3=(k+3)+1 by omega,pow_succ]
    nlinarith

theorem primitive_power {b p : ℕ} (hb : 3≤b) (hp : p.Prime) (hop : Odd p) (j : ℕ) :
    ∃ q, q.Prime ∧ q∣1+b^(p^(j+1)) ∧ orderOf (-(b : ZMod q))=p^(j+1) := by
  let x := b^(p^j)
  have hx : 3≤x := hb.trans (by
    have hk : 0<p^j := pow_pos hp.pos _
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=b) (by omega : 0<b)
      (show 1≤p^j by omega))
  obtain ⟨Q,hQ,hcong⟩ := exists_quot_mod (z:=x) hop
  have h3p : 3≤p := by have := hp.two_le; have hn := Nat.odd_iff.mp hop; omega
  have hlt : p<Q := by
    have h := growth x hx (p-3)
    rw [show p-3+3=p by omega] at h
    by_contra! hn
    have hh := Nat.mul_le_mul_left (x+1) hn
    rw [Nat.mul_comm (x+1) p] at hh
    omega
  have hnew : ∃q, q.Prime ∧ q∣Q ∧ ¬q∣x+1 := by
    by_contra! all
    have unique {q} (hq : q.Prime) (hqd : q∣Q) : q=p := by
      have hd := all q hq hqd
      have hqp : q∣p := Nat.modEq_zero_iff_dvd.mp
        (((show Q ≡ p [MOD x+1] from hcong).of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hqd))
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    let k := Q.primeFactorsList.length
    have heq : Q=p^k := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) unique
    have hk : 0<k := by
      by_contra! hz
      have : k=0 := by omega
      rw [this,pow_zero] at heq
      omega
    have hd : p∣x+1 := all p hp (heq ▸ dvd_pow_self _ hk.ne')
    have hnd : ¬p∣x := fun h => hp.not_dvd_one (Nat.dvd_add_iff_right h |>.mpr hd)
    have : Fact p.Prime := ⟨hp⟩
    have hL := padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) (by omega) hd hnd hop
    rw [one_pow,add_comm (x^p) 1,hQ,heq,padicValNat.mul (by omega) (pow_ne_zero _ hp.ne_zero),
      padicValNat.prime_pow] at hL
    rw [padicValNat.self hp.one_lt] at hL
    have : k=1 := by omega
    rw [this,pow_one] at heq
    omega
  obtain ⟨q,hq,hqd,hqo⟩ := hnew
  have hfull : q∣1+b^(p^(j+1)) := by
    rw [pow_succ p,pow_mul]
    exact hQ ▸ dvd_mul_of_dvd_right hqd _
  refine ⟨q,hq,hfull,?_⟩
  have link (k : ℕ) : (-(b:ZMod q))^(p^k)=1 ↔ q∣1+b^(p^k) := by
    rw [(hop.pow).neg_pow,← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  obtain ⟨i,hi,horder⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one ((link (j+1)).mpr hfull))
  by_cases hij : i≤j
  · have hd := (link j).mp (orderOf_dvd_iff_pow_eq_one.mp (horder ▸ pow_dvd_pow p hij))
    exact (hqo (by simpa [x,add_comm] using hd)).elim
  · rwa [show i=j+1 by omega] at horder

end OMA.UnitaryMultiplicity
namespace OMA.UnitaryForest
theorem seed_prime_257 {e : ℕ} (he : 0 < e) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠257 ∧ p∣1+257^e := by
  have hpos : 1 < (1+257^e)/2 := by
    have hbig : 257 ≤ 257^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<257) he)
    omega
  have hmod : (1+257^e)%4=2 := by
    rw [Nat.add_mod,Nat.pow_mod 257 e 4,show 257%4=1 by decide,one_pow]
    decide
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hpos)
  have hd : (1+257^e)/2 ∣ 1+257^e := ⟨2,by omega⟩
  have hs := hpd.trans hd
  refine ⟨p,hp,?_,?_,hs⟩
  · rintro rfl
    omega
  · rintro rfl
    have := dvd_pow_self 257 (by omega : e≠0)
    omega

end OMA.UnitaryForest
namespace OMA.UnitaryMultiplicity
open Finset
open OMA.UnitaryForest (seed_prime_257)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)

def Ω (u : ℕ) : ℕ := ∑ p ∈ u.primeFactors, u.factorization p

noncomputable def sources (b u : ℕ) : Finset ℕ :=
  (b^u+1).primeFactors.filter fun q => q≠2 ∧ orderOf (-(b:ZMod q))≠1

theorem odd_indices {p k : ℕ} (hp : p.Prime) (hk : k≠0) : p^k ≠ 1 := by
  exact ne_of_gt (Nat.one_lt_pow hk hp.one_lt)

theorem two_excluded {b q k : ℕ} (hk : 0<k) (hd : q∣1+b^k)
    (ho : orderOf (-(b:ZMod q))=k) (hk1 : k≠1) : q≠2 := by
  rintro rfl
  have hd' := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hd'
  have hn : (b:ZMod 2) ≠ 0 := by intro h; simp [h, hk.ne'] at hd'
  have h1 := (show ∀ z:ZMod 2, z≠0 → z=1 by decide) _ hn
  have hm : (-(b:ZMod 2))=1 := by rw [h1]; decide
  rw [hm,orderOf_one] at ho
  exact hk1 ho.symm

theorem odd_power_dvd {b k u : ℕ} (hu : Odd u) (hd : k∣u) : 1+b^k ∣ b^u+1 := by
  obtain ⟨m,rfl⟩ := hd
  have hm := (Nat.odd_mul.mp hu).2
  rw [pow_mul]
  simpa only [add_comm, one_pow] using hm.nat_add_dvd_pow_add_pow (b^k) 1

theorem count_sources {b u : ℕ} (hb : 3≤b) (hu : Odd u) : Ω u ≤ (sources b u).card := by
  classical
  let D := u.primeFactors.sigma fun p => range (u.factorization p)
  have spec (i : D) : ∃ q ∈ sources b u, orderOf (-(b:ZMod q)) = i.val.1 ^ (i.val.2+1) := by
    obtain ⟨hp, hj⟩ := mem_sigma.mp i.property
    have prime := Nat.prime_of_mem_primeFactors hp
    have hd := prime.pow_dvd_iff_le_factorization (ne_of_gt hu.pos) |>.mpr (mem_range.mp hj)
    obtain ⟨t,ht⟩ := Nat.dvd_of_mem_primeFactors hp
    have odd := (Nat.odd_mul.mp (ht ▸ hu)).1
    obtain ⟨q,hq,hqk,ho⟩ := primitive_power hb prime odd i.val.2
    have hn := odd_indices prime (Nat.succ_ne_zero i.val.2)
    have hqu := hqk.trans (odd_power_dvd hu hd)
    exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqu,by positivity⟩,
      two_excluded (pow_pos prime.pos _) hqk ho hn, ho ▸ hn⟩,ho⟩
  choose f hmem horder using spec
  have hinj : Function.Injective (fun i : D => (⟨f i,hmem i⟩ : sources b u)) := by
    rintro ⟨⟨p,i⟩,hi⟩ ⟨⟨r,j⟩,hj⟩ he
    have hp := Nat.prime_of_mem_primeFactors (mem_sigma.mp hi).1
    have hr := Nat.prime_of_mem_primeFactors (mem_sigma.mp hj).1
    have h := congrArg (fun q : sources b u => orderOf (-(b:ZMod q.val))) he
    dsimp only at h
    rw [horder,horder] at h
    obtain ⟨rfl,rfl⟩ := hp.pow_inj hr h
    rfl
  simpa [Ω,D,Finset.card_sigma] using card_le_card_of_injective hinj

end OMA.UnitaryMultiplicity
namespace OMA.UnitaryMultiplicity
open Finset
open OMA.UnitaryForest (seed_prime_257)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)

noncomputable def terminalSet (P : Finset ℕ) : Finset ℕ :=
  P.filter fun q => ∀ r∈P, ¬q∣r+1

theorem seed_count {a e u v E : ℕ} {P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (ha : a=8*u) (he : e=E*v) (hE : 0<E) (hu : Odd u) (hv : Odd v)
    (bal : (2^a+1)*(1+257^e)*∏ p∈P,(p+1) = 2^(a+1)*257^e*∏ p∈P,p) :
    Ω u + Ω v + 1 ≤ (terminalSet P).card := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^e) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_,start,_,excl,_,_,start',excl'⟩ := facts hp hK bal
  let b := 257^E
  have htwo : 2^a=256^u := by rw [ha,pow_mul]; rfl
  have h257 : 257^e=b^v := by rw [he,pow_mul]
  have bpos : 257≤b := by simpa [b] using (Nat.pow_le_pow_right (by decide : 0<257) hE)
  have lb := count_sources (b:=256) (by decide) hu
  have rb := count_sources (b:=b) (by omega) hv
  have two {q} (h : q∈sources 256 u) : q.Prime ∧ q≠2 ∧ q∉({257}:Finset ℕ) ∧ q∣2^a+1 := by
    obtain ⟨ht,h2,ho⟩ := mem_filter.mp h
    refine ⟨Nat.prime_of_mem_primeFactors ht,h2,?_,htwo ▸ Nat.dvd_of_mem_primeFactors ht⟩
    intro hm
    obtain rfl := mem_singleton.mp hm
    have hy : -(256:ZMod 257)=1 := by decide
    rw [show ((256:ℕ):ZMod 257)=256 by norm_num,hy,orderOf_one] at ho
    exact ho rfl
  have repeated {q} (hq : q.Prime) (h2 : q≠2) (hd : q∣1+257^e) :
      q.Prime ∧ q≠2 ∧ q∉({257}:Finset ℕ) ∧ q∣1+257^e := by
    refine ⟨hq,h2,?_,hd⟩
    intro hm
    obtain rfl := mem_singleton.mp hm
    have hpos : 0<e := he ▸ Nat.mul_pos hE hv.pos
    have hbad := (Nat.dvd_add_left (dvd_pow_self 257 hpos.ne')).mp hd
    norm_num at hbad
  obtain ⟨s,hs,hs2,hsz,hsd⟩ := seed_prime_257 hE
  have sd : s∣1+257^e := by rw [h257,add_comm]; exact hsd.trans (by simpa only [pow_one,b] using (odd_power_dvd (b:=b) hv (one_dvd v)))
  have sout : s∉sources b v := by
    intro hm
    obtain ⟨_,_,ho⟩ := mem_filter.mp hm
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hsd
    push_cast at hcast
    have hy : -(b:ZMod s)=1 := by dsimp [b]; push_cast; linear_combination -hcast
    exact ho (hy ▸ orderOf_one)
  let R := insert s (sources b v)
  have right {q} (h : q∈R) : q.Prime ∧ q≠2 ∧ q∉({257}:Finset ℕ) ∧ q∣1+257^e := by
    rcases mem_insert.mp h with rfl | ht
    · exact repeated hs hs2 sd
    · obtain ⟨hm,h2,ho⟩ := mem_filter.mp ht
      apply repeated (Nat.prime_of_mem_primeFactors hm) h2
      rw [h257,add_comm]
      exact Nat.dvd_of_mem_primeFactors hm
  have hd : Disjoint (sources 256 u) R := by
    apply disjoint_left.mpr
    intro q hq hr
    obtain ⟨hpr,h2,hz,hl⟩ := two hq
    exact S_sq hp hK bal hpr h2 hz ((mul_dvd_mul hl (right hr).2.2.2).mul_right _)
  have hsset : sources 256 u ∪ R ⊆ terminalSet P := by
    intro q hm
    rcases mem_union.mp hm with hl | hr
    · obtain ⟨hpr,h2,hz,hl⟩ := two hl
      exact mem_filter.mpr ⟨start _ hpr h2 hz hl,excl _ hpr h2 hz hl⟩
    · obtain ⟨hpr,h2,hz,hr⟩ := right hr
      exact mem_filter.mpr ⟨start' _ hpr h2 hz hr,excl' _ hpr h2 hz hr⟩
  have hc := card_le_card hsset
  rw [card_union_of_disjoint hd,show R=insert s (sources b v) by rfl,card_insert_of_notMem sout] at hc
  omega

#print axioms seed_count
end OMA.UnitaryMultiplicity

namespace OMA.UnitaryMultiplicity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

abbrev support (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))

theorem balance257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    :
    (∀ p ∈ support n, p.Prime ∧ p ≠ 2) ∧
    (2^n.factorization 2+1)*(1+257^n.factorization 257)*∏ p∈support n,(p+1) =
      2^(n.factorization 2+1)*257^n.factorization 257*∏ p∈support n,p := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs1 (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hpz : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hpz ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  exact kernel_balance_one hn hzpf (by decide) hs1

theorem unitary_terminal_count {n u E v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n=8*u) (he : n.factorization 257=E*v)
    (hE : 0<E) (hu : Odd u) (hv : Odd v) :
    Ω u + Ω v + 1 ≤ (terminalSet (support n)).card := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  exact seed_count hp ((Nat.factorization_def n Nat.prime_two).trans ha) he hE hu hv bal

#print axioms unitary_terminal_count
end OMA.UnitaryMultiplicity
