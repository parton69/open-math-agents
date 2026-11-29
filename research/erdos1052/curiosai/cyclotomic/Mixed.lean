import Budget

/-! Mixed cyclotomic layers. In increasing order of prime index, all the
witnesses are distinct, even when several different index primes occur. -/
namespace OMA.BinaryLayers

private theorem strip_large_prime {z r x : ℕ} (hz : z.Prime) (hr : r.Prime)
    (h2 : r≠2) (h : z≤r) (hd : z∣x^r+1) : z∣x+1 := by
  have : Fact z.Prime := ⟨hz⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have hp : (-(x:ZMod z))^r=1 := by rw [(hr.odd_of_ne_two h2).neg_pow]; linear_combination -he
  have hn : -(x:ZMod z)≠0 := by intro e; rw [e,zero_pow hr.ne_zero] at hp;exact zero_ne_one hp
  have ord := orderOf_dvd_of_pow_eq_one hp
  rcases (Nat.dvd_prime hr).mp ord with one|eq
  · have hh := pow_orderOf_eq_one (-(x:ZMod z))
    rw [one,pow_one] at hh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hh
  · have dd := ZMod.orderOf_dvd_card_sub_one hn
    rw [eq] at dd
    have := Nat.le_of_dvd (by have :=hz.two_le;omega : 0<z-1) dd
    have := hz.two_le
    omega

private theorem strip_large {z x : ℕ} (hz : z.Prime) (l : List ℕ)
    (h : ∀ r∈l,r.Prime ∧ r≠2 ∧ z≤r) (hd : z∣x^l.prod+1) : z∣x+1 := by
  induction l generalizing x with
  | nil => simpa using hd
  | cons r l ih =>
    obtain ⟨hr,r2,rz⟩:=h r (by simp)
    rw [List.prod_cons,pow_mul] at hd
    exact strip_large_prime hz hr r2 rz (ih (fun v hv=>h _ (by simp [hv])) hd)

private theorem odd_prod (l : List ℕ) (h : ∀ r∈l,Odd r) : Odd l.prod := by
  induction l with
  | nil => exact odd_one
  | cons x l ih => exact (h x (by simp)).mul (ih fun r hr=>h r (by simp [hr]))

/-- For any ordered list of eligible primes, repeated with multiplicity, every
index supplies its own new prime in the final binary source. -/
theorem mixed_layers {x B : ℕ} (l : List ℕ) (hord : l.Pairwise (·≤·))
    (hx : Even x) (h3 : x%3=1)
    (typ : ∀ z∈l,z.Prime ∧ z≠2 ∧ z%3=2 ∧ B≤z)
    (div : ∀ z∈l,z∣x^l.prod+1) :
    ∃ S : Finset ℕ, S.card=l.length ∧ ∀q∈S,q.Prime ∧ q%3=2 ∧ B<q ∧ q∣x^l.prod+1 ∧ ¬q∣x+1 := by
  induction l generalizing x with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons z l ih =>
    obtain ⟨hz,z2,z3,Bz⟩:=typ z (by simp)
    obtain ⟨first,sorted⟩:=List.pairwise_cons.mp hord
    have hxz : z∣x+1 := by
      apply strip_large hz (z::l) _ (div z (by simp))
      intro r hr
      obtain ⟨pr,p2,_⟩:=typ r hr
      exact ⟨pr,p2,(List.mem_cons.mp hr).elim (fun e=>by omega) (fun e=>first r e)⟩
    have zo:=hz.odd_of_ne_two z2
    have hbase : x+1∣x^z+1 := by simpa using zo.nat_add_dvd_pow_add_pow x 1
    have next : (x^z)%3=1 := by rw [Nat.pow_mod,h3,one_pow];decide
    obtain ⟨S,hc,hs⟩:=ih sorted (Even.pow_of_ne_zero hx hz.ne_zero) next
      (fun r hr=>typ r (by simp [hr])) (fun r hr=>by simpa [pow_mul] using div r (by simp [hr]))
    obtain ⟨q,pr,rr,_,qd,qn⟩:=layer_prime hz z2 z3 hx h3 hxz
    have qhigh := Nat.le_of_dvd (by have :=pr.two_le;omega : 0<q-1) (layer_order_dvd hz zo pr qd qn)
    have qnin : q∉S := fun h=> (hs q h).2.2.2.2 qd
    have lp : Odd l.prod := by
      apply odd_prod
      intro r hr
      obtain ⟨hp,he,_⟩:=typ r (by simp [hr])
      exact hp.odd_of_ne_two he
    have hfinal : x^z+1∣(x^z)^l.prod+1 := by simpa using lp.nat_add_dvd_pow_add_pow (x^z) 1
    refine ⟨insert q S,by simp [qnin,hc],?_⟩
    intro r hr
    rw [List.prod_cons,pow_mul]
    rcases Finset.mem_insert.mp hr with rfl|hm
    · exact ⟨pr,rr,by omega,qd.trans hfinal,qn⟩
    · obtain ⟨rp,rc,rl,rd,rn⟩:=hs r hm
      exact ⟨rp,rc,rl,rd,fun h=>rn (h.trans hbase)⟩

end OMA.BinaryLayers
#print axioms OMA.BinaryLayers.mixed_layers
