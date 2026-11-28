import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Fresh structure in the prime-successor forest rooted at the least dyadic 257 seed.

Human parton69, CurioSAI Lab; agent Codex; model gpt-6.2-astra.
The cleared unitary balance and its successor consequences are from the imported event
reduction. The finite dyadic exclusions through exponent 8 follow @ayutaz's note #200051.
The known six-prime registry and supplier alternatives are @physbuzz's work; our
results on that branch take only 5 and 19 as inputs. The cofactor base-2 Fermat certificate,
the arithmetic bound on pure terminals, the child blocks, and the uniform branching
alternative were derived and checked independently by our research group.

For T at least 9 and odd v, every odd prime q dividing 257^(2^T)+1 is a terminal when
the exponent at 257 is 2^T*v. The positive squarefree product m of its simple children
satisfies m>1 and m=1 modulo both 3 and 512, conditionally on the simple core 5,19.
In particular q has a simple child outside 3,5,7,19,31,223. For T=10 at least two
distinct base terminals each have such a child, without factoring the 8197-bit odd
cofactor. More generally for every positive T, even independently of 5 or 19, either
two distinct base terminals occur, or the sole base terminal's descendant tree
splits into distinct simple primes within the first five checked vertices.

All modular powers and finite tests are checked by the Lean kernel.
-/
namespace OMA.UnitaryForest
structure Ctx (P : Finset ℕ) (z : ℕ) : Prop where
  hz : z.Prime
  big : 4 ≤ z
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  close : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  unique : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q
  square : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c*c ∣ p+1

abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z} : Finset ℕ))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts S_sq one_add_pow_dvd_of_odd_mul)
theorem balance257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    :
    (∀ p ∈ simple n 257, p.Prime ∧ p ≠ 2) ∧
    (2^n.factorization 2+1)*(1+257^n.factorization 257)*∏ p∈simple n 257,(p+1) =
      2^(n.factorization 2+1)*257^n.factorization 257*∏ p∈simple n 257,p := by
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

theorem eight_dvd_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (he : Even (n.factorization 257)) :
    8 ∣ n.factorization 257 := by
  let e := n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^e) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_,_,_,_,_,sq,start',_⟩ := facts hp hK bal
  change 8∣e
  by_contra h8
  have h2 : 2∣e := even_iff_two_dvd.mp he
  rcases (by omega : e%4=2 ∨ e%8=4) with h | h
  · have hseed := one_add_pow_dvd_of_odd_mul (z:=257) (e0:=2) h
    have h25 := (by decide : 5*5 ∣ 1+257^2).trans hseed
    exact S_sq hp hK bal (by decide : Nat.Prime 5) (by decide) (by decide)
      ((h25.mul_left _).mul_right _)
  · have hseed := one_add_pow_dvd_of_odd_mul (z:=257) (e0:=4) h
    have h17 := (by decide : 17∣1+257^4).trans hseed
    have h17P := start' 17 (by decide) (by decide) (by decide) h17
    exact sq 3 (by decide) (by decide) (by decide) 17 h17P (by decide)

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

theorem allowed {P : Finset ℕ} (C : Ctx P 257) (h5 : 5∈P) :
    ∀ p ∈ P, (decide (p≤5) || decide (p%3=1)) = true := by
  intro p hp
  by_cases h : p ≤ 5
  · simp [h]
  have h3 : ¬3 ∣ p := fun hd => by
    have := ((C.primes _ hp).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have no : ¬3 ∣ p+1 := fun hd => by
    have := C.unique 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 hd (by decide)
    omega
  have hp3 : p%3=1 := by omega
  simp [hp3]

theorem two_adic_order {q t : ℕ} [Fact q.Prime] (hq : q≠2) {x : ZMod q}
    (hneg : x^(2^t : ℕ) = -1) : 2^(t+1)∣q-1 := by
  have hp := (Fact.out : q.Prime)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : x^(2^t : ℕ) ≠ 1 := by
    intro h
    have hz : ((2:ℕ):ZMod q)=0 := by rw [Nat.cast_ofNat]; linear_combination hneg-h
    exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hfull : x^(2^(t+1) : ℕ)=1 := by rw [pow_succ (2:ℕ),pow_mul,hneg];norm_num
  have hord : orderOf x=2^(t+1) := orderOf_eq_prime_pow hn hfull
  have hne : x≠0 := by intro h; rw [h] at hfull; simp at hfull
  exact hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

theorem dyadic_seed {q b t e : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (ht : 2^t∣e) (hs : q∣b^e+1) : 2^(t+1)∣q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,rfl⟩ := ht
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hc
  apply two_adic_order (x:=(b:ZMod q)^u) hq2
  rw [←pow_mul,Nat.mul_comm u]
  linear_combination hc

set_option maxRecDepth 4096 in
theorem sixteen_dvd_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) : 16∣n.factorization 257 := by
  have h8 := eight_dvd_even hn hs he
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨nxt,_,_,_,_,sq,start',_⟩ := facts hp hK bal
  by_contra h16
  have hr := one_add_pow_dvd_of_odd_mul (z:=257) (e0:=8) (show n.factorization 257%(2*8)=8 by omega)
  have h193 := start' 193 (by decide) (by decide) (by decide) ((by decide : 193∣1+257^8).trans hr)
  have h97 := nxt 97 (by decide) (by decide) (by decide) 193 h193 (by decide)
  exact sq 7 (by decide) (by decide) (by decide) 97 h97 (by decide)


end OMA.UnitaryForest

namespace OMA.UnitaryForest

theorem pure_dyadic {q e t v j : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (he : e=2^(8+t)*v) (hqseed : q∣257^e+1) (hpure : q+1=2*257^j) :
    2^t∣j := by
  by_cases ht : t=0
  · simp [ht]
  have hj : j≠0 := by rintro rfl; norm_num at hpure; have := hq.two_le; omega
  have hgt : 1<257^j := Nat.one_lt_pow hj (by decide)
  have hs := dyadic_seed (t:=8+t) hq hq2 (he ▸ dvd_mul_right _ _) hqseed
  have heq : q-1=2*(257^j-1) := by omega
  rw [heq,pow_succ,mul_comm (2^(8+t)) 2] at hs
  have hval := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hs
  have h9 : 512∣257^j-1 := (show 2^9∣2^(8+t) from pow_dvd_pow 2 (by omega)).trans hval
  have je : Even j := by
    by_contra h
    obtain ⟨l,hl⟩ := Nat.not_even_iff_odd.mp h
    have hm : 257^j%512=257 := by
      rw [hl,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (257^2) l 512,
        show (257:ℕ)^2%512=1 by decide,one_pow]
      norm_num
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 257^j-1≠0)).mp hval
  have hLTE := padicValNat.pow_two_sub_one (by decide : 1<257) (by decide : ¬2∣257) hj je
  have a : 1≤padicValNat 2 (257+1) := (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  have b : ¬2≤padicValNat 2 (257+1) := fun h => (by decide : ¬2^2∣257+1)
    ((padicValNat_dvd_iff_le (by decide)).mpr h)
  have c : 8≤padicValNat 2 (257-1) := (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  have f : ¬9≤padicValNat 2 (257-1) := fun h => (by decide : ¬2^9∣257-1)
    ((padicValNat_dvd_iff_le (by decide)).mpr h)
  exact (padicValNat_dvd_iff_le hj).mpr (by omega)

theorem pure_fermat_divisor {q j e t v : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (he : e=2^(8+t)*v) (hd : q∣257^e+1) (hj : q+1=2*257^j) :
    q∣2^(256*v)-1 ∨ q∣2^(256*v)+1 := by
  obtain ⟨k,hk⟩ := pure_dyadic hq hq2 he hd hj
  have hm : e=2^t*(256*v) := by rw [he,pow_add];norm_num;ring
  have z (l : ℕ) : (257:ZMod q)^(2^t*l)=((257:ZMod q)^(2^t))^l := pow_mul ..
  let b : ZMod q := 257^(2^t)
  have hseed : b^(256*v)= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    rw [hm,z] at h
    change ((257:ZMod q)^(2^t))^(256*v)= -1
    linear_combination h
  have hpure : (2:ZMod q)*b^k=1 := by
    have h := congrArg (Nat.cast : ℕ→ZMod q) hj
    push_cast at h
    simp only [ZMod.natCast_self,zero_add] at h
    rw [hk,z] at h
    exact h.symm
  have hpow := congrArg (fun x:ZMod q => x^(256*v)) hpure
  simp only [mul_pow,one_pow,←pow_mul] at hpow
  rw [Nat.mul_comm k (256*v),pow_mul b (256*v) k,hseed] at hpow
  rcases Nat.even_or_odd k with heven | hodd
  · left
    rw [heven.neg_one_pow,mul_one] at hpow
    have hpos : 1≤2^(256*v) := Nat.one_le_pow _ _ (by decide)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub hpos]
    linear_combination hpow
  · right
    rw [hodd.neg_one_pow,mul_neg, mul_one] at hpow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hpow

theorem pure_cut {q j e t v : ℕ} (hq : q.Prime) (hq2 : q≠2) (hv : 0<v)
    (he : e=2^(8+t)*v) (hd : q∣257^e+1) (hj : q+1=2*257^j) :
    j<32*v := by
  have mpos : 1<2^(256*v) := Nat.one_lt_pow (by omega) (by decide)
  have hle : q≤2^(256*v)+1 := by
    rcases pure_fermat_divisor hq hq2 he hd hj with h | h
    · have := Nat.le_of_dvd (by omega : 0<2^(256*v)-1) h
      omega
    · exact Nat.le_of_dvd (by positivity) h
  by_contra! hn
  have jpos : j≠0 := by omega
  have hlt : 2^(256*v)<257^j := by
    have e : 256*v=8*(32*v) := by omega
    rw [e,pow_mul,show (2:ℕ)^8=256 by decide]
    exact (Nat.pow_le_pow_right (by decide) hn).trans_lt (Nat.pow_lt_pow_left (by decide) jpos)
  omega

set_option maxRecDepth 4096 in
theorem no_pure_power_terminal {q j e t : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (he : e=2^(8+t)) (hd : q∣257^e+1) : q+1≠2*257^j := by
  intro hj
  have hf := pure_fermat_divisor (v:=1) hq hq2 (by simpa using he) hd hj
  have hc := pure_cut (v:=1) hq hq2 (by decide) (by simpa using he) hd hj
  have jpos : j≠0 := by rintro rfl; norm_num at hj; have := hq.two_le; omega
  have hn : ∀ l ∈ List.range 32, l≠0 → ¬((2*257^l-1)∣2^256-1 ∨ (2*257^l-1)∣2^256+1) := by decide
  have eq : q=2*257^j-1 := by omega
  exact hn j (List.mem_range.mpr (by omega)) jpos (by simpa [eq] using hf)

#print axioms pure_cut
#print axioms no_pure_power_terminal
end OMA.UnitaryForest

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
    simp [Nat.mul_mod,Nat.add_mod,hq3,hm3,Nat.pow_mod] at hmod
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

namespace OMA.UnitaryForest

def runResidue (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,e,a => (e,a)
  | f+1,x,e,a => runResidue m f ((x*x)%m) (e/2) (if e%2=1 then (a*x)%m else a)

theorem runResidue_sound (m f x e a : ℕ) :
    let r := runResidue m f x e a
    r.1=0 → (r.2:ZMod m)=(a:ZMod m)*(x:ZMod m)^e := by
  induction f generalizing x e a with
  | zero =>
    simp only [runResidue]
    rintro rfl
    simp
  | succ f ih =>
    simp only [runResidue]
    intro h
    rw [ih _ _ _ h,ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
    split_ifs with he
    · rw [ZMod.natCast_mod,Nat.cast_mul,show e=2*(e/2)+1 by omega]
      rw [show (2*(e/2)+1)/2=e/2 by omega,pow_succ]
      ring
    · congr 1
      congr 1
      omega

abbrev cofactor : ℕ := (257^1024+1)/2

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cofactor_composite : ¬cofactor.Prime := by
  let r := runResidue cofactor 8197 2 (cofactor-1) 1
  have hc : r.1=0 ∧ r.2<cofactor ∧ r.2≠1 := by decide +kernel
  have h := runResidue_sound cofactor 8197 2 (cofactor-1) 1 hc.1
  intro hp
  have : Fact cofactor.Prime := ⟨hp⟩
  have hn : (2:ZMod cofactor) ≠0 := by
    intro h2
    have hd := (ZMod.natCast_eq_zero_iff 2 cofactor).mp (by simpa using h2)
    exact (by decide : ¬cofactor∣2) hd
  have hpw := ZMod.pow_card_sub_one_eq_one hn
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul,hpw] at h
  have hv := congrArg ZMod.val h
  change (r.2 : ZMod cofactor).val = _ at hv
  rw [ZMod.val_natCast_of_lt hc.2.1,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp.one_lt] at hv
  exact hc.2.2 hv

#print axioms cofactor_composite
end OMA.UnitaryForest

namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq)

theorem two_prime_divisors {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime) (hs : Squarefree m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣m ∧ q∣m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  obtain ⟨r,hr⟩ := hd
  have hr1 : r≠1 := by rintro rfl; simp only [mul_one] at hr; exact hc (hr ▸ hp)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hr1
  refine ⟨p,q,hp,hq,?_,⟨r,hr⟩,hr ▸ dvd_mul_of_dvd_right hqd p⟩
  rintro rfl
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
    (hr ▸ mul_dvd_mul_left p hqd)

set_option maxRecDepth 8192 in
theorem two_base_blocks {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=1024*v) (hv : Odd v)
    (h5 : 5∈simple n 257) (h19 : 19∈simple n 257) :
    ∃ q r : ℕ, q≠r ∧ BaseBlock n q ∧ BaseBlock n r ∧
      ∃ p∈simple n 257, ∃ s∈simple n 257, p≠s ∧
        p∉({3,5,7,19,31,223}:Finset ℕ) ∧ s∉({3,5,7,19,31,223}:Finset ℕ) ∧ p∣q+1 ∧ s∣r+1 := by
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hc : cofactor ∣ 1+257^1024 := ⟨2,by decide⟩
  have hfull : cofactor ∣ 1+257^n.factorization 257 := by
    rw [he,pow_mul]
    exact hc.trans (by simpa [add_comm] using hv.nat_add_dvd_pow_add_pow (257^1024) 1)
  have h2 : ¬2∣cofactor := by decide
  have h257 : ¬257∣cofactor := by decide
  have hsq : Squarefree cofactor := Nat.squarefree_iff_prime_squarefree.mpr fun p hpr h => by
    have hpd := (dvd_mul_right p p).trans h
    have hp2 : p≠2 := fun e => h2 (e ▸ hpd)
    have hpz : p≠257 := fun e => h257 (e ▸ hpd)
    exact S_sq hp hK bal hpr hp2 (by simpa using hpz) (((h.trans hfull).mul_left _).mul_right _)
  obtain ⟨q,r,hq,hr,hne,hqd,hrd⟩ := two_prime_divisors (by decide : 1 < cofactor) cofactor_composite hsq
  have block (x : ℕ) (hx : x.Prime) (xd : x∣cofactor) : BaseBlock n x :=
    base_block (t:=1) hn hs he hv h5 h19 hx (fun e => h2 (e ▸ xd)) (xd.trans hc)
  have Bq := block q hq hqd
  have Br := block r hr hrd
  obtain ⟨p,hpP,hpout,hpq⟩ := Bq.outside
  obtain ⟨s,hsP,hsout,hsr⟩ := Br.outside
  refine ⟨q,r,hne,Bq,Br,p,hpP,s,hsP,?_,hpout,hsout,hpq,hsr⟩
  rintro rfl
  have hz' : p≠257 := by simpa using (Finset.mem_filter.mp hpP).2
  obtain ⟨C,_⟩ := system257 hn hs
  exact hne (C.unique _ (C.primes p hpP).1 (C.primes p hpP).2 hz' _ Bq.mem _ Br.mem hpq hsr)

#print axioms two_base_blocks
end OMA.UnitaryForest

namespace OMA.UnitaryForest

def Fork (P : Finset ℕ) (q : ℕ) : Prop :=
  ∃ p∈P, ∃ r∈P, p≠r ∧ p∣q+1 ∧ r∣q+1

theorem singleton_child {P : Finset ℕ} (C : Ctx P 257) {q x : ℕ}
    (hq : q∈P) (hx : 1 < x) (hd : q+1=2*x) (h2 : ¬2∣x) (hz : ¬257∣x)
    (hn : ¬Fork P q) : x∈P := by
  have xd : x∣q+1 := ⟨2,by omega⟩
  have incl {p : ℕ} (hp : p.Prime) (h : p∣x) : p∈P :=
    C.close p hp (fun ep => h2 (ep ▸ h)) (fun ep => hz (ep ▸ h)) q hq (h.trans xd)
  by_cases xp : x.Prime
  · exact incl xp (dvd_refl _)
  have sq : Squarefree x := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 => by
    have d := (dvd_mul_right p p).trans hp2
    exact C.square p hp (fun ep => h2 (ep ▸ d)) (fun ep => hz (ep ▸ d)) q hq (hp2.trans xd)
  obtain ⟨p,r,hp,hr,hne,hpd,hrd⟩ := two_prime_divisors hx xp sq
  exact (hn ⟨p,incl hp hpd,r,incl hr hrd,hne,hpd.trans xd,hrd.trans xd⟩).elim

theorem sq77 (T : ℕ) : 257^(2^T)%77∈([26,60,58,53,37]:List ℕ) := by
  induction T with
  | zero => decide
  | succ T ih =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
    rw [pow_succ (2:ℕ),pow_mul,pow_two,Nat.mul_mod]
    rcases ih with h|h|h|h|h <;> rw [h] <;> decide

theorem obstruction77 {k T : ℕ} (hA : 257^(2^T)=128*k+1) :
    7∣32*k+1 ∨ 11∣16*k+1 ∨ 11∣2*k+1 := by
  have h := sq77 T
  rw [hA] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

def Down (P : Finset ℕ) (k c : ℕ) : Prop :=
  ∀ d∈([64,32,16,8,4,2]:List ℕ), c≤d → d*k+1∈P

set_option maxRecDepth 8192 in
theorem singleton_fork {n T v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=2^T*v) (hv : Odd v) (hT : 1≤T)
    (hprime : ((257^(2^T)+1)/2).Prime) :
    let k := (257^(2^T)-1)/128
    ∃ c∈([64,32,16,8,4]:List ℕ), Down (simple n 257) k c ∧ Fork (simple n 257) (c*k+1) := by
  let A := 257^(2^T)
  let k := (A-1)/128
  have ha128 : A%128=1 := by
    dsimp [A]
    rw [Nat.pow_mod 257 (2^T) 128,show 257%128=1 by decide,one_pow]
    decide
  have haBig : 66049≤A := by
    change 257^2 ≤ 257^(2^T)
    apply Nat.pow_le_pow_right (by decide)
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) hT
  have hA : A=128*k+1 := by dsimp only [k];omega
  have kbig : 500≤k := by omega
  have hm : (A+1)/2=64*k+1 := by omega
  have hmp : (64*k+1).Prime := hm ▸ hprime
  obtain ⟨C,start⟩ := system257 hn hs
  have hseed : 64*k+1 ∣ 1+257^n.factorization 257 := by
    rw [he,pow_mul]
    have hd : 64*k+1 ∣ 1+A := ⟨2,by omega⟩
    exact hd.trans (by simpa [add_comm,A] using hv.nat_add_dvd_pow_add_pow A 1)
  have hstart := (start _ hmp (by omega) (by omega) hseed).1
  have h257 : 257∣128*k+1 := hA ▸ dvd_pow_self _ (pow_ne_zero _ (by decide))
  have hk : k%257=2 := by omega
  change ∃ c∈([64,32,16,8,4]:List ℕ), Down (simple n 257) k c ∧ Fork (simple n 257) (c*k+1)
  by_contra! no
  have d64 : Down (simple n 257) k 64 := by
    intro d hd hle
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hstart | omega
  have next (c : ℕ) (hc : c∈([32,16,8,4,2]:List ℕ))
      (hcu : 2*c∈([64,32,16,8,4]:List ℕ)) (prev : Down (simple n 257) k (2*c)) :
      Down (simple n 257) k c := by
    have hbig : 2*c∈([64,32,16,8,4,2]:List ℕ) := List.mem_append_left [2] hcu
    have hin := prev _ hbig (le_refl _)
    have cur : c*k+1∈simple n 257 := by
      apply singleton_child C hin _ (by ring) _ _ (no _ hcu prev)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> omega
      · have hw : (c*k+1)%257=(c*2+1)%257 := by
          rw [Nat.add_mod,Nat.mul_mod,hk];simp [Nat.add_mod,Nat.mul_mod]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        intro hz
        have h0 := Nat.mod_eq_zero_of_dvd hz
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num at hw <;> omega
    intro d hd hcd
    by_cases ed : c=d
    · exact ed ▸ cur
    apply prev _ hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd hc
    omega
  have d32 := next 32 (by decide) (by decide) d64
  have d16 := next 16 (by decide) (by decide) d32
  have d8 := next 8 (by decide) (by decide) d16
  have d4 := next 4 (by decide) (by decide) d8
  have d2 := next 2 (by decide) (by decide) d4
  have h32 := d2 32 (by decide) (by decide)
  have h16 := d2 16 (by decide) (by decide)
  have h2 := d2 2 (by decide) (by decide)
  rcases obstruction77 hA with h|h|h
  · have := ((C.primes _ h32).1.eq_one_or_self_of_dvd 7 h).resolve_left (by decide)
    omega
  · have := ((C.primes _ h16).1.eq_one_or_self_of_dvd 11 h).resolve_left (by decide)
    omega
  · have := ((C.primes _ h2).1.eq_one_or_self_of_dvd 11 h).resolve_left (by decide)
    omega

#print axioms singleton_fork
end OMA.UnitaryForest

namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq)

theorem base_forest_dichotomy {n T v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=2^T*v) (hv : Odd v) (hT : 1≤T) :
    let A := 257^(2^T)
    let M := (A+1)/2
    let k := (A-1)/128
    (∃ p∈simple n 257, ∃ q∈simple n 257, p≠q ∧ p∣M ∧ q∣M ∧
      (∀ r∈simple n 257, ¬p∣r+1) ∧ (∀ r∈simple n 257, ¬q∣r+1)) ∨
      ∃ c∈([64,32,16,8,4]:List ℕ), Down (simple n 257) k c ∧ Fork (simple n 257) (c*k+1) := by
  let A := 257^(2^T)
  let M := (A+1)/2
  by_cases hpr : M.Prime
  · exact Or.inr (singleton_fork hn hs he hv hT hpr)
  left
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^n.factorization 257) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have ha4 : A%4=1 := by
    dsimp [A]
    rw [Nat.pow_mod 257 (2^T) 4,show 257%4=1 by decide,one_pow]
    decide
  have haf : 257∣A := dvd_pow_self _ (pow_ne_zero _ (by decide))
  have haPos : 257≤A := by
    simpa [A] using (Nat.pow_le_pow_right (n:=257) (by decide) (Nat.one_le_pow T 2 (by decide)))
  have hc : M∣1+A := ⟨2,by dsimp [M];omega⟩
  have hfull : M∣1+257^n.factorization 257 := by
    rw [he,pow_mul]
    exact hc.trans (by simpa [add_comm,A] using hv.nat_add_dvd_pow_add_pow A 1)
  have h2 : ¬2∣M := by dsimp [M];omega
  have h257 : ¬257∣M := fun d => by have := d.trans hc;omega
  have hsq : Squarefree M := Nat.squarefree_iff_prime_squarefree.mpr fun p hprime h => by
    have hpd := (dvd_mul_right p p).trans h
    have hp2 : p≠2 := fun e => h2 (e ▸ hpd)
    have hpz : p≠257 := fun e => h257 (e ▸ hpd)
    exact S_sq hp hK bal hprime hp2 (by simpa using hpz) (((h.trans hfull).mul_left _).mul_right _)
  obtain ⟨p,q,hp,hq,hne,hpd,hqd⟩ := two_prime_divisors (show 1 < M by dsimp [M];omega) hpr hsq
  obtain ⟨_,start⟩ := system257 hn hs
  obtain ⟨hpm,hpt⟩ := start p hp (fun e => h2 (e ▸ hpd)) (fun e => h257 (e ▸ hpd)) (hpd.trans hfull)
  obtain ⟨hqm,hqt⟩ := start q hq (fun e => h2 (e ▸ hqd)) (fun e => h257 (e ▸ hqd)) (hqd.trans hfull)
  exact ⟨p,hpm,q,hqm,hne,hpd,hqd,hpt,hqt⟩

#print axioms base_forest_dichotomy
end OMA.UnitaryForest

