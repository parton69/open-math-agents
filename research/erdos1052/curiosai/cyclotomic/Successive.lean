import Layer
import Mathlib.FieldTheory.Finite.Basic

/-! Distinct prime divisors in successive cyclotomic layers, with a prescribed residue
modulo three and an order condition modulo the index prime. -/
namespace OMA.BinaryLayers

theorem layer_order_dvd {x z q : ℕ} (hz : z.Prime) (hoz : Odd z) (hq : q.Prime)
    (hd : q∣x^z+1) (hn : ¬q∣x+1) : z∣q-1 := by
  have : Fact z.Prime := ⟨hz⟩
  have : Fact q.Prime := ⟨hq⟩
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hx
  have hp : (-(x : ZMod q))^z=1 := by rw [hoz.neg_pow];linear_combination -hx
  have hne : -(x : ZMod q)≠1 := by
    intro e
    apply hn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -e
  have hnonzero : -(x : ZMod q)≠0 := by intro e;rw [e,zero_pow hz.ne_zero] at hp;exact zero_ne_one hp
  exact orderOf_eq_prime hp hne ▸ ZMod.orderOf_dvd_card_sub_one hnonzero

/-- Each raising to the odd prime z supplies a distinct new prime q congruent to
2 modulo 3 and 1 modulo z. None of the supplied primes divides the initial x+1. -/
theorem successive_layers {x z : ℕ} (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2)
    (hx2 : Even x) (hx3 : x%3=1) (hdiv : z∣x+1) (t : ℕ) :
    ∃ S : Finset ℕ, S.card=t ∧ ∀ q∈S,
      q.Prime ∧ q%3=2 ∧ z∣q-1 ∧ q≠z ∧ q∣x^(z^t)+1 ∧ ¬q∣x+1 := by
  have zo:=hz.odd_of_ne_two hz2
  induction t with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨S,hc,hs⟩:=ih
    let y:=x^(z^t)
    have ho : Odd (z^t) := zo.pow
    have hbase : x+1∣y+1 := by simpa [y] using ho.nat_add_dvd_pow_add_pow x 1
    have hext : y+1∣y^z+1 := by simpa using zo.nat_add_dvd_pow_add_pow y 1
    have hy : Even y := hx2.pow_of_ne_zero (pow_ne_zero _ hz.ne_zero)
    have hym : y%3=1 := by dsimp [y];rw [Nat.pow_mod,hx3,one_pow];decide
    obtain ⟨q,hq,hr,hqz,hd,hn⟩:=layer_prime hz hz2 hz3 hy hym (hdiv.trans hbase)
    have hnew : q∉S := fun h=>hn (hs q h).2.2.2.2.1
    refine ⟨insert q S,by rw [Finset.card_insert_of_notMem hnew,hc],?_⟩
    intro p hp
    rw [pow_succ z,pow_mul]
    rcases Finset.mem_insert.mp hp with rfl|hm
    · exact ⟨hq,hr,layer_order_dvd hz zo hq hd hn,hqz,hd,fun d=>hn (d.trans hbase)⟩
    · obtain ⟨pp,pr,po,pz,pd,pn⟩:=hs p hm
      exact ⟨pp,pr,po,pz,pd.trans hext,pn⟩

end OMA.BinaryLayers
#print axioms OMA.BinaryLayers.successive_layers
