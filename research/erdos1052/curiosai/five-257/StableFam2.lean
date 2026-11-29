import StableFam2Mask0
import StableFam2Mask1
import StableFam2Mask2
import StableFam2Mask3
import StableFam2Mask4
import StableFam2Mask5
import StableFam2Mask6
import StableFam2Mask7
import StableFam2Mask8
import StableFam2Mask9
import StableFam2Mask10
import StableFam2Mask11
import StableFam2Mask12
import StableFam2Mask13
import StableFam2Mask14
import StableFam2Mask15

namespace OMA.UnitaryForest.Base10.StableFam2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem impossible {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (known : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927]:List ℕ),p∈P) : False := by
  have gap := C.gap known (by decide) (by decide +kernel : jumpOk [3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927] 6359=true)
  have g0 : (∀p∈[3, 5, 19],p∈F) ∨ (∀p∈[3, 5, 19],p∈G) := by
    apply C.monochromatic (r:=3) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e5 := C.same 5 (known _ (by decide)) 3 (known _ (by decide)) (by decide)
    have e19 := C.same 19 (known _ (by decide)) 5 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl|rfl
    · exact Iff.rfl
    · exact e5
    · exact (e19).trans e5
  have g1 : (∀p∈[7, 223, 1783],p∈F) ∨ (∀p∈[7, 223, 1783],p∈G) := by
    apply C.monochromatic (r:=7) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e223 := C.same 223 (known _ (by decide)) 7 (known _ (by decide)) (by decide)
    have e1783 := C.same 1783 (known _ (by decide)) 223 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl|rfl
    · exact Iff.rfl
    · exact e223
    · exact (e1783).trans e223
  have g2 : (∀p∈[31, 991, 7927],p∈F) ∨ (∀p∈[31, 991, 7927],p∈G) := by
    apply C.monochromatic (r:=31) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e991 := C.same 991 (known _ (by decide)) 31 (known _ (by decide)) (by decide)
    have e7927 := C.same 7927 (known _ (by decide)) 991 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl|rfl
    · exact Iff.rfl
    · exact e991
    · exact (e7927).trans e991
  have g3 : (∀p∈[4111],p∈F) ∨ (∀p∈[4111],p∈G) := by
    apply C.monochromatic (r:=4111) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact Iff.rfl
  rcases g0 with h0 | h0
  · rcases g1 with h1 | h1
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([]:List ℕ),p∈G := by simp
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask15 C hd he hm sf sg
        · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([4111]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl
              · exact h3 4111 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask7 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([3, 5, 7, 19, 223, 1783, 4111]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
          have sy : ∀p∈([31, 991, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask11 C hd he hm sf sg
        · have sx : ∀p∈([3, 5, 7, 19, 223, 1783]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
          have sy : ∀p∈([31, 991, 4111, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask3 C hd he hm sf sg
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([3, 5, 19, 31, 991, 4111, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([7, 223, 1783]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask13 C hd he hm sf sg
        · have sx : ∀p∈([3, 5, 19, 31, 991, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([7, 223, 1783, 4111]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask5 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([3, 5, 19, 4111]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
              · exact h3 4111 (by decide)
          have sy : ∀p∈([7, 31, 223, 991, 1783, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask9 C hd he hm sf sg
        · have sx : ∀p∈([3, 5, 19]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
          have sy : ∀p∈([7, 31, 223, 991, 1783, 4111, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask1 C hd he hm sf sg
  · rcases g1 with h1 | h1
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([7, 31, 223, 991, 1783, 4111, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([3, 5, 19]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask14 C hd he hm sf sg
        · have sx : ∀p∈([7, 31, 223, 991, 1783, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([3, 5, 19, 4111]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
              · exact h3 4111 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask6 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([7, 223, 1783, 4111]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
          have sy : ∀p∈([3, 5, 19, 31, 991, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask10 C hd he hm sf sg
        · have sx : ∀p∈([7, 223, 1783]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl
              · exact h1 7 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
          have sy : ∀p∈([3, 5, 19, 31, 991, 4111, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask2 C hd he hm sf sg
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([31, 991, 4111, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([3, 5, 7, 19, 223, 1783]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask12 C hd he hm sf sg
        · have sx : ∀p∈([31, 991, 7927]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl
              · exact h2 31 (by decide)
              · exact h2 991 (by decide)
              · exact h2 7927 (by decide)
          have sy : ∀p∈([3, 5, 7, 19, 223, 1783, 4111]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h1 223 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask4 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · have sx : ∀p∈([4111]:List ℕ),p∈F := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl
              · exact h3 4111 (by decide)
          have sy : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask8 C hd he hm sf sg
        · have sx : ∀p∈([]:List ℕ),p∈F := by simp
          have sy : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927]:List ℕ),p∈G := by
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h0 3 (by decide)
              · exact h0 5 (by decide)
              · exact h1 7 (by decide)
              · exact h0 19 (by decide)
              · exact h2 31 (by decide)
              · exact h1 223 (by decide)
              · exact h2 991 (by decide)
              · exact h1 1783 (by decide)
              · exact h3 4111 (by decide)
              · exact h2 7927 (by decide)
          obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
            (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
          exact mask0 C hd he hm sf sg

#print axioms impossible
end OMA.UnitaryForest.Base10.StableFam2
