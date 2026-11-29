import DickmanData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Basic

namespace OMA.SharpAdjacent

def scale : ℕ := 10^30

def unpack (data : Array ℕ) (i : ℕ) : ℕ :=
  (data[i / 20]?.getD 0 / 2^(100 * (i % 20))) % 2^100

def lo : ℕ → ℕ := unpack lowerData
def up : ℕ → ℕ := unpack upperData

def midIndex (i k : ℕ) : ℕ := i - 79 + 2*k

def midpointTerm [Add R] [OfNat R 0] (f : ℕ → R) (i k : ℕ) : R :=
  let j := midIndex i k
  if j = 80 then f 80 + (if i = 81 then 0 else f 81) else f j + f j

def midpoint [AddMonoid R] (f : ℕ → R) (i : ℕ) : R :=
  ((List.range 40).map (midpointTerm f i)).sum

def trapezoid [AddMonoid R] (f : ℕ → R) (i : ℕ) : R :=
  f (i - 80) + ((List.range 79).map (fun k =>
    let j := i - 79 + k
    f j + f j)).sum

def midDivisor (i : ℕ) : ℕ := if i = 81 then i - 1 else i
def trapDivisor (i : ℕ) : ℕ := 2*i-1

def rowOK (i : ℕ) : Bool :=
  if i ≤ 80 then decide (lo i = scale ∧ up i = scale)
  else
    decide (midDivisor i * lo i ≤ midpoint lo i) &&
    decide (trapezoid up i ≤ trapDivisor i * up i)

def pageOK (p : ℕ) : Bool :=
  (List.range 40).all (fun k =>
    let i := 40*p + k
    if i ≤ 880 then rowOK i else true)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem page0 : pageOK 0 = true := by decide +kernel
private theorem page1 : pageOK 1 = true := by decide +kernel
private theorem page2 : pageOK 2 = true := by decide +kernel
private theorem page3 : pageOK 3 = true := by decide +kernel
private theorem page4 : pageOK 4 = true := by decide +kernel
private theorem page5 : pageOK 5 = true := by decide +kernel
private theorem page6 : pageOK 6 = true := by decide +kernel
private theorem page7 : pageOK 7 = true := by decide +kernel
private theorem page8 : pageOK 8 = true := by decide +kernel
private theorem page9 : pageOK 9 = true := by decide +kernel
private theorem page10 : pageOK 10 = true := by decide +kernel
private theorem page11 : pageOK 11 = true := by decide +kernel
private theorem page12 : pageOK 12 = true := by decide +kernel
private theorem page13 : pageOK 13 = true := by decide +kernel
private theorem page14 : pageOK 14 = true := by decide +kernel
private theorem page15 : pageOK 15 = true := by decide +kernel
private theorem page16 : pageOK 16 = true := by decide +kernel
private theorem page17 : pageOK 17 = true := by decide +kernel
private theorem page18 : pageOK 18 = true := by decide +kernel
private theorem page19 : pageOK 19 = true := by decide +kernel
private theorem page20 : pageOK 20 = true := by decide +kernel
private theorem page21 : pageOK 21 = true := by decide +kernel
private theorem page22 : pageOK 22 = true := by decide +kernel

private theorem all_pages (p : ℕ) (hp : p ≤ 22) : pageOK p = true := by
  interval_cases p
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22

theorem check_row {i : ℕ} (hi : i ≤ 880) : rowOK i = true := by
  have hp : i / 40 ≤ 22 := by omega
  have hq := all_pages (i / 40) hp
  have h := List.all_eq_true.mp hq (i % 40) (List.mem_range.mpr (by omega))
  simpa [show 40 * (i / 40) + i % 40 = i by omega, hi] using h


end OMA.SharpAdjacent
