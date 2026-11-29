import OptionalRatio
import SumCapacity

/-! Sharp upper abundance from a lower bound on either the product of components or the
product of their successors. The common inequality puts all excess mass in one coordinate. -/
namespace OMA.ComponentSearch

theorem pow_floor_le_prod {u : ℕ} (L : List ℕ) (hu : ∀x∈L,u≤x) : u^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (hu x (by simp)) (ih fun y hy => hu y (by simp [hy]))

theorem concentrated_products {u : ℕ} (x : ℕ) (xs : List ℕ) (hu : ∀y∈x::xs,u≤y) :
    ((x::xs).map (·+1)).prod * u^xs.length ≤
    (u+1)^xs.length * ((x::xs).prod + u^xs.length) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    let V := (y::ys).prod
    let B := u^ys.length
    let A := (u+1)^ys.length
    have hy : ∀z∈y::ys,u≤z := fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hx := hu x (by simp)
    have hv : u*B ≤ V := by simpa [V,B,pow_succ'] using pow_floor_le_prod (y::ys) hy
    have hpair : (x+1)*u*(V+B) ≤ (u+1)*(x*V+u*B) := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hv
      rw [ha,hb]
      nlinarith only [Nat.zero_le (a*b)]
    have hi := Nat.mul_le_mul_left ((x+1)*u) (ih y hy)
    have hh := Nat.mul_le_mul_left A hpair
    change (x+1)*((y::ys).map (·+1)).prod*u^((y::ys).length) ≤
      (u+1)^((y::ys).length)*(x*V+u^((y::ys).length))
    simp only [List.length_cons,pow_succ']
    change (x+1)*((y::ys).map (·+1)).prod*(u*B) ≤ ((u+1)*A)*(x*V+u*B)
    change (x+1)*u*(((y::ys).map (·+1)).prod*B) ≤ (x+1)*u*(A*(V+B)) at hi
    calc
      _ = (x+1)*u*(((y::ys).map (·+1)).prod*B) := by ring
      _ ≤ (x+1)*u*(A*(V+B)) := hi
      _ = A*((x+1)*u*(V+B)) := by ring
      _ ≤ A*((u+1)*(x*V+u*B)) := hh
      _ = _ := by ring

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.concentrated_products
