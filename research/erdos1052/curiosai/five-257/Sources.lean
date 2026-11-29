import Forest

/-! Both seeds need a different simple terminal prime, even when the repeated prime divides the two-seed. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq)

theorem seed_prime_two {a : ℕ} (ha : 10 ≤ a) (he : Even a) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 ∧ p ∣ 2^a+1 := by
  by_contra! h
  have ha0 : a ≠ 0 := by omega
  have htwo : ¬ 2 ∣ 2^a+1 := by
    have h0 := dvd_pow_self 2 ha0
    omega
  have h257 : ∀ {p : ℕ}, p.Prime → p ∣ 2^a+1 → p=257 := by
    intro p hp hd
    by_contra hne
    exact h p hp (fun h => htwo (h ▸ hd)) hne hd
  let k := (2^a+1).primeFactorsList.length
  have hk : 2^a+1 = 257^k := Nat.eq_prime_pow_of_unique_prime_dvd (by positivity) h257
  have ha9 : 9 ≤ a := by omega
  have hd : 512 ∣ 2^a := by
    change 2^9 ∣ 2^a
    exact pow_dvd_pow _ ha9
  obtain ⟨j,hj⟩ := he
  have hodd : k % 2 = 1 := by
    by_contra hbad
    have hke : k=2*(k/2) := by omega
    have hmod := congrArg (fun x : ℕ => x%3) hk
    rw [hj, ← two_mul,pow_mul, hke,pow_mul] at hmod
    simp [Nat.add_mod,Nat.pow_mod,show (2:ℕ)^2%3=1 by decide,
      show (257:ℕ)^2%3=1 by decide] at hmod
  have hko : k=2*(k/2)+1 := by omega
  have hm := congrArg (fun x : ℕ => x%512) hk
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,hko,pow_succ,pow_mul,Nat.mul_mod,
    Nat.pow_mod (257^2) (k/2) 512,show (257:ℕ)^2%512=1 by decide] at hm
  norm_num at hm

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

theorem sixteen_of_seed {q b e : ℕ} (hq : q.Prime) (hq2 : q≠2) (he : 8∣e)
    (hd : q∣b^e+1) : q%16=1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k,rfl⟩ := he
  let x : ZMod q := (b : ZMod q)^k
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hh
  have hx : x^(2^3:ℕ) = -1 := by
    change ((b : ZMod q)^k)^8 = -1
    rw [← pow_mul,Nat.mul_comm k 8]
    linear_combination hh
  have hn : x^(2^3:ℕ) ≠ 1 := by
    intro h
    have hz : ((2:ℕ):ZMod q)=0 := by rw [Nat.cast_ofNat]; linear_combination hx-h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hp : x^(2^(3+1):ℕ)=1 := by rw [pow_succ (2:ℕ),pow_mul,hx];norm_num
  have hord : orderOf x = 2^4 := orderOf_eq_prime_pow hn hp
  have hne : x≠0 := by intro h; rw [h] at hp; norm_num at hp
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  rw [hord] at hdiv
  norm_num at hdiv
  have := hq.two_le
  omega

structure Terminals (P : Finset ℕ) : Prop where
  exists_pair : ∃ p∈P, ∃ q∈P, p≠q ∧ p%16=1 ∧ q%16=1 ∧
    (∀ r∈P, ¬p∣r+1) ∧ (∀ r∈P, ¬q∣r+1)

theorem terminal_pair {a e : ℕ} {P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (ha : 10≤a) (ha8 : 8∣a) (he : 0<e) (he8 : 8∣e)
    (bal : (2^a+1)*(1+257^e)*∏ p∈P,(p+1) = 2^(a+1)*257^e*∏ p∈P,p) :
    Terminals P := by
  have hz : Nat.Prime 257 := by norm_num
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^e) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_,start,_,excl,_,_,start',excl'⟩ := facts hp hK bal
  obtain ⟨p,hp0,hp2,hpz,hpd⟩ := seed_prime_two ha (even_iff_two_dvd.mpr ((by decide : 2∣8).trans ha8))
  obtain ⟨q,hq0,hq2,hqz,hqd⟩ := seed_prime_257 he
  have pn : p∉({257}:Finset ℕ) := by simpa using hpz
  have qn : q∉({257}:Finset ℕ) := by simpa using hqz
  constructor
  refine ⟨p,start p hp0 hp2 pn hpd,q,start' q hq0 hq2 qn hqd,?_,sixteen_of_seed hp0 hp2 ha8 hpd,
    sixteen_of_seed (b:=257) hq0 hq2 he8 (by simpa [add_comm] using hqd),excl _ hp0 hp2 pn hpd,
    excl' _ hq0 hq2 qn hqd⟩
  rintro rfl
  exact S_sq hp hK bal hp0 hp2 pn ((mul_dvd_mul hpd hqd).mul_right _)

#print axioms terminal_pair
end OMA.UnitaryForest
