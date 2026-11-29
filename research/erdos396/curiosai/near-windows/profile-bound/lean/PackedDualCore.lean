import Mathlib

/-! Exact integer dot products of the eight-bin carries via packed coefficient polynomials. -/
namespace CurioSAI.PackedDual

structure Term where
  left : Nat
  right : Nat
  price : Int

structure Table where
  width : Nat
  features : Array Nat
  counts : Array Nat
  terms : List Term
  envelopes : Array Nat
  columns : Array Nat
  totals : Array Nat
  denominator : Int
  error : Int
  near : Bool

def base : Nat := 2^72
def bias : Nat := 2^48

def get (v : Array Nat) (i : Nat) : Nat := (v[i]?).getD 0

def digit (w i : Nat) : Nat := (w >>> (8*i)) % 256

def polynomial (t : Table) (s : Nat) : Int :=
  let w := get t.features s
  let initial : Nat := bias * (((1 <<< (72*t.width)) - 1) / (base-1))
  t.terms.foldl (fun z term => z + term.price *
    ((digit w term.left <<< (72*term.right) : Nat) +
     (digit w term.right <<< (72*term.left) : Nat) : Nat)) (initial:ℤ)

def column (t : Table) (s : Nat) : Nat :=
  let w := get t.features s
  (List.range t.width).foldl (fun z i => (z <<< 72) + digit w i) 0

def total (t : Table) (s : Nat) : Nat :=
  let w := get t.features s
  (List.range t.width).foldl (fun z i => z + digit w i) 0

def score (t : Table) (i j : Nat) : Int :=
  let w := (get t.envelopes i * get t.columns j) >>> (72*(t.width-1))
  ((w%base:Nat):Int) - (bias * get t.totals j : Nat)

def cost (t : Table) (i j : Nat) : Int :=
  let x := get t.counts i
  let y := get t.counts j
  if t.near then (if x+y≤1 then 2 else 0) else ((x:ℤ)-(y:ℤ)).natAbs

def sizeOK (t : Table) : Bool :=
  t.terms.all (fun term => term.left < t.width && term.right < t.width) &&
  decide ((t.terms.map (fun term => term.price.natAbs*510)).sum < bias) &&
  decide (2*bias*t.width*255<base)

def rowOK (t : Table) (s : Nat) : Bool :=
  decide (polynomial t s = (get t.envelopes s:ℤ)) &&
  decide (column t s = get t.columns s) && decide (total t s = get t.totals s) &&
  (List.range 128).all (fun j => decide (score t s j ≤ t.denominator*cost t s j+t.error))

def page (t : Table) (k : Nat) : Bool := (List.range 8).all (fun j => rowOK t (8*k+j))

theorem bounds_of_pages (t : Table) (h : ∀ k < 16, page t k=true)
    (i j : Nat) (hi : i<128) (hj : j<128) :
    polynomial t i = (get t.envelopes i:ℤ) ∧ column t i = get t.columns i ∧
    total t i = get t.totals i ∧ score t i j ≤ t.denominator*cost t i j+t.error := by
  have p := List.all_eq_true.mp (h (i/8) (by omega)) (i%8) (List.mem_range.mpr (by omega : i%8<8))
  have id : 8*(i/8)+i%8=i := by omega
  rw [id] at p
  have ⟨r,comp⟩ := Bool.and_eq_true_iff.mp p
  have ⟨r,st⟩ := Bool.and_eq_true_iff.mp r
  have ⟨pol,col⟩ := Bool.and_eq_true_iff.mp r
  exact ⟨of_decide_eq_true pol,of_decide_eq_true col,of_decide_eq_true st,
    of_decide_eq_true (List.all_eq_true.mp comp j (List.mem_range.mpr hj))⟩

end CurioSAI.PackedDual
