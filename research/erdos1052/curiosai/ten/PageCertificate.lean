import StrongPages
import ZeroRange
namespace OMA.ComponentSearch

theorem strongPaged {v : StrongNode} {k : ℕ} {pages : List (List ℕ)}
    (hop : v.options (k+1)=some pages.flatten)
    (hp : ∀pg∈pages,pg.all (v.childOkay k)=true) : v.verified (k+1)=true := by
  apply strongNode_pages hop
  intro x hx
  obtain ⟨pg,hpg,hx⟩:=List.mem_flatten.mp hx
  exact List.all_eq_true.mp (hp pg hpg) x hx

end OMA.ComponentSearch
