import ConcentratedTail

/-! Two tests for a tail, using the product of its optional components and the product
of their successors. All quantities are integers and both checks use one elementary inequality. -/
namespace OMA.ComponentSearch

private theorem transfer_bound {X Y R V Z : ℕ} (hr : R≤V)
    (h : X*V≤Y*V+Z) : X*R≤Y*R+Z := by
  by_cases hh : X≤Y
  · exact (Nat.mul_le_mul_right R hh).trans (Nat.le_add_right _ _)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hr
  rw [hd,Nat.mul_add,Nat.mul_add] at h
  have hh' := Nat.mul_le_mul_right d (Nat.le_of_not_ge hh)
  omega

theorem compressed_bounds {u p q x Vlow Wlow : ℕ} {xs : List ℕ}
    (hfloor : ∀y∈x::xs,u≤y) (hbal : p*(x::xs).prod≤q*((x::xs).map (·+1)).prod)
    (hv : Vlow≤(x::xs).prod) (hw : Wlow≤((x::xs).map (·+1)).prod) :
    p*u^xs.length*Vlow ≤ q*(u+1)^xs.length*(Vlow+u^xs.length) ∧
    p*u^xs.length*Wlow ≤ q*(u+1)^xs.length*Wlow + p*u^xs.length*(u+1)^xs.length := by
  let A := u^xs.length
  let B := (u+1)^xs.length
  let V := (x::xs).prod
  let W := ((x::xs).map (·+1)).prod
  have hc : W*A ≤ B*(V+A) := concentrated_products x xs hfloor
  change p*V≤q*W at hbal
  change Vlow≤V at hv
  change Wlow≤W at hw
  change p*A*Vlow≤q*B*(Vlow+A) ∧ p*A*Wlow≤q*B*Wlow+p*A*B
  constructor
  · rw [Nat.mul_add]
    apply transfer_bound hv
    calc
      p*A*V = A*(p*V) := by ring
      _ ≤ A*(q*W) := Nat.mul_le_mul_left _ hbal
      _ = q*(W*A) := by ring
      _ ≤ q*(B*(V+A)) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  · apply transfer_bound hw
    calc
      p*A*W = p*(W*A) := by ring
      _ ≤ p*(B*(V+A)) := Nat.mul_le_mul_left _ hc
      _ = B*(p*V)+p*A*B := by ring
      _ ≤ B*(q*W)+p*A*B := Nat.add_le_add_right (Nat.mul_le_mul_left _ hbal) _
      _ = _ := by ring

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.compressed_bounds
