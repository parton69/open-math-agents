import PureSeed

/-! Every odd prime of the minimal dyadic 257 source has a nonempty block of simple children. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

structure BaseBlock (n q : ℕ) : Prop where
  mem : q∈simple n 257
  terminal : ∀ r∈simple n 257, ¬q∣r+1
  children : ∃ j m : ℕ, q+1=2*257^j*m ∧ 1 < m ∧ m%512=1 ∧ m%3=1 ∧
    Squarefree m ∧ ∀ p∈m.primeFactors, p∈simple n 257 ∧ p≠3 ∧ p≠5 ∧ p%3=1

theorem system257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    Ctx (simple n 257) 257 ∧
    (∀ q, q.Prime → q≠2 → q≠257 → q∣1+257^n.factorization 257 →
      q∈simple n 257 ∧ ∀ r∈simple n 257, ¬q∣r+1) := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨nxt,_,uni,_,_,sq,start,stop⟩ := facts hp hK bal
  exact ⟨⟨hz,by decide,hp,fun c hc h2 hz => nxt c hc h2 (by simpa using hz),
    fun c hc h2 hz => uni c hc h2 (by simpa using hz),
    fun c hc h2 hz => sq c hc h2 (by simpa using hz)⟩,
    fun q hq h2 hz hd => ⟨start _ hq h2 (by simpa using hz) hd,stop _ hq h2 (by simpa using hz) hd⟩⟩

set_option maxRecDepth 8192 in
theorem nine_dyadic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) (h5 : 5∈simple n 257) (h19 : 19∈simple n 257) :
    512∣n.factorization 257 := by
  /- The finite dyadic obstructions are due to @ayutaz (#200051). -/
  have h16 := sixteen_dvd_even hn hs he
  obtain ⟨C,start⟩ := system257 hn hs
  let e := n.factorization 257
  change 512∣e
  by_contra hn512
  have force (b q : ℕ) (hq : q.Prime) (h2 : q≠2) (hz : q≠257) (hd : q∣1+257^b)
      (hm : e%(2*b)=b) : q∈simple n 257 := (start _ hq h2 hz
    (hd.trans (one_add_pow_dvd_of_odd_mul (z:=257) (e0:=b) hm))).1
  change 16∣e at h16
  rcases (by omega : e%32=16 ∨ e%64=32 ∨ e%128=64 ∨ e%256=128 ∨ e%512=256) with h|h|h|h|h
  · exact C.square 7 (by decide) (by decide) (by decide) 97
      (force 16 97 (by decide) (by decide) (by decide) (by decide) h) (by decide)
  · exact C.square 3 (by decide) (by decide) (by decide) 65537
      (force 32 65537 (by norm_num) (by decide) (by decide) (by decide) h) (by decide)
  · have hq := force 64 769 (by decide) (by decide) (by decide) (by decide) h
    exact (by decide : (769:ℕ)≠19) (C.unique 5 (by decide) (by decide) (by decide) 769 hq 19 h19 (by decide) (by decide))
  · have hq := force 128 7681 (by norm_num) (by decide) (by decide) (by decide) h
    have h23 := C.close 23 (by decide) (by decide) (by decide) 7681 hq (by decide)
    exact (by decide : (23:ℕ)≠5) (C.unique 3 (by decide) (by decide) (by decide) 23 h23 5 h5 (by decide) (by decide))
  · have hq := force 256 25601 (by norm_num) (by decide) (by decide) (by decide) h
    exact C.square 3 (by decide) (by decide) (by decide) 17
      (C.close 17 (by decide) (by decide) (by decide) 25601 hq (by decide)) (by decide)

set_option maxRecDepth 8192 in
theorem base_block {n q t v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=2^(9+t)*v) (hv : Odd v) (h5 : 5∈simple n 257) (h19 : 19∈simple n 257)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣1+257^(2^(9+t))) : BaseBlock n q := by
  obtain ⟨C,start⟩ := system257 hn hs
  have hE : 0<2^(9+t) := by positivity
  have hqz : q≠257 := by
    rintro rfl
    have := dvd_pow_self 257 hE.ne'
    omega
  have hseed : q∣1+257^n.factorization 257 := by
    rw [he,pow_mul]
    exact hd.trans (by simpa [add_comm] using hv.nat_add_dvd_pow_add_pow (257^(2^(9+t))) 1)
  obtain ⟨hqP,hterm⟩ := start q hq hq2 hqz hseed
  have hbase := dyadic_seed (t:=9) hq hq2
    (show 2^9 ∣ 2^(9+t) from pow_dvd_pow 2 (by omega)) (by simpa [add_comm] using hd : q∣257^(2^(9+t))+1)
  norm_num at hbase
  have hqp := hq.two_le
  have qmin : 1025≤q := by omega
  have hq3 : q%3=1 := by
    have hh := allowed C h5 q hqP
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
    omega
  let s := (q+1)/2
  let j := s.factorization 257
  let m := s/257^j
  have hspos : 0<s := by dsimp [s];omega
  have ms : 257^j*m=s := Nat.ordProj_mul_ordCompl_eq_self s 257
  have hj : q+1=2*257^j*m := by rw [mul_assoc,ms]; dsimp [s];omega
  have hnon : 1 < m := by
    have hnp := no_pure_power_terminal (j:=j) (t:=t+1) hq hq2 (e:=2^(9+t)) (by rw [show 9+t=8+(t+1) by omega])
      (by simpa [add_comm] using hd)
    have hm0 : m≠0 := fun h => hspos.ne' (by simpa [h] using ms.symm)
    have hm1 : m≠1 := fun h => hnp (by simpa [h] using hj)
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0,hm1⟩
  have hmz : ¬257∣m := Nat.not_dvd_ordCompl C.hz hspos.ne'
  have mdiv : m∣q+1 := hj ▸ dvd_mul_left _ _
  have hm2 : ¬2∣m := by
    intro h
    obtain ⟨w,hw⟩ := h
    rw [hw] at hj
    have hm : 2*257^j*(2*w)=4*(257^j*w) := by ring
    omega
  have mspec (p) (hp : p.Prime) (hdp : p∣m) : p∈simple n 257 ∧ p≠3 ∧ p≠5 ∧ p%3=1 := by
    have h2 : p≠2 := fun e => hm2 (e ▸ hdp)
    have hz : p≠257 := fun e => hmz (e ▸ hdp)
    have hpf := hdp.trans mdiv
    have hm := C.close p hp h2 hz q hqP hpf
    have no3 : p≠3 := by
      rintro rfl
      have hh := C.unique 3 hp h2 hz q hqP 5 h5 hpf (by decide)
      omega
    have no5 : p≠5 := by
      rintro rfl
      have hh := C.unique 5 hp h2 hz q hqP 19 h19 hpf (by decide)
      omega
    have hx := allowed C h5 p hm
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hx
    have p2 := hp.two_le
    exact ⟨hm,no3,no5,by rcases hx with h|h; interval_cases p <;> norm_num at *; exact h⟩
  have hsq : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hh => by
    have hpd := (dvd_mul_right p p).trans hh
    have h2 : p≠2 := fun e => hm2 (e ▸ hpd)
    have hz : p≠257 := fun e => hmz (e ▸ hpd)
    exact C.square p hp h2 hz q hqP (hh.trans mdiv)
  have hm3 : m%3=1 := by
    have hmod : ∏ p∈m.primeFactors,p ≡ ∏ _p∈m.primeFactors,1 [MOD 3] :=
      Nat.ModEq.prod fun p hp => (mspec p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)).2.2.2
    exact (show m ≡ 1 [MOD 3] by simpa [Nat.prod_primeFactors_of_squarefree hsq] using hmod)
  have je : Even j := by
    by_contra h
    obtain ⟨r,hr⟩ := Nat.not_even_iff_odd.mp h
    have hmod := congrArg (fun i:ℕ => i%3) hj
    rw [hr,pow_succ,pow_mul] at hmod
    simp [Nat.mul_mod,Nat.add_mod,hq3,hm3,Nat.pow_mod,show (257:ℕ)^2%3=1 by decide] at hmod
  have hj512 : 257^j%512=1 := by
    obtain ⟨l,hl⟩ := je
    rw [hl,←two_mul,pow_mul,Nat.pow_mod,show (257:ℕ)^2%512=1 by decide,one_pow]
    decide
  have hm512 : m%512=1 := by
    have hh := congrArg (fun i:ℕ => i%512) ms
    rw [Nat.mul_mod,hj512,one_mul,Nat.mod_mod] at hh
    dsimp [s] at hh
    omega
  exact ⟨hqP,hterm,j,m,hj,hnon,hm512,hm3,hsq,fun p hp =>
    mspec p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

theorem BaseBlock.outside {n q : ℕ} (B : BaseBlock n q) :
    ∃ p∈simple n 257, p∉({3,5,7,19,31,223}:Finset ℕ) ∧ p∣q+1 := by
  obtain ⟨j,m,hm,h1,h512,_,hsq,hpr⟩ := B.children
  by_contra! all
  let R : Finset ℕ := {3,5,7,19,31,223}
  have sub : m.primeFactors⊆R := by
    intro p hp
    by_contra h
    exact all p (hpr p hp).1 h ((Nat.dvd_of_mem_primeFactors hp).trans (hm ▸ dvd_mul_left _ _))
  have test : ∀ S∈R.powerset, 1 < (∏ x∈S,x) → (∏ x∈S,x)%512≠1 := by decide
  have no := test m.primeFactors (Finset.mem_powerset.mpr sub)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at no
  exact no h1 h512

theorem exists_base_block {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) (h5 : 5∈simple n 257) (h19 : 19∈simple n 257) :
    ∃ q, BaseBlock n q ∧ ∃ p∈simple n 257, p∉({3,5,7,19,31,223}:Finset ℕ) ∧ p∣q+1 := by
  have hepos := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn.2.ne').mp
    ((hs 257).mpr rfl).2.2
  obtain ⟨k,hk⟩ := nine_dyadic hn hs he h5 h19
  obtain ⟨t,v,hv,ht⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k≠0)
  have hexp : n.factorization 257=2^(9+t)*v := by rw [hk,ht,pow_add];norm_num;ring
  obtain ⟨q,hq,hq2,_,hd⟩ := seed_prime_257 (show 0<2^(9+t) by positivity)
  have B := base_block hn hs hexp hv h5 h19 hq hq2 hd
  refine ⟨q,B,?_⟩
  exact B.outside

#print axioms base_block
#print axioms exists_base_block
end OMA.UnitaryForest
