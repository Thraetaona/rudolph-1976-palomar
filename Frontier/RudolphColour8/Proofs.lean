module

public import Frontier.RudolphColour8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphColour8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphStar8 Frontier.RudolphGluing8
variable {ι : Type}
theorem along : Along_Stmt := by
  intro X ι _ U V a i e l r m left right
  let b : C(Δ2,I) := ⟨fun y => ⟨((y.val.1:ℝ) + y.val.2)/2,by
    constructor <;> linarith [y.val.1.property.1,y.val.1.property.2,y.val.2.property.1,y.val.2.property.2]⟩,
      by fun_prop⟩
  refine ⟨e.comp b,?_,?_,?_,?_,left,right⟩
  · ext t
    apply congrArg e
    apply Subtype.ext
    change ((t:ℝ) + t)/2 = t
    ring
  · intro t
    apply l
    change ((t:ℝ)+0)/2 < 1
    linarith [t.property.2]
  · intro t
    apply r
    change 0 < (1+(t:ℝ))/2
    linarith [t.property.1]
  refine Eq.trans ?_ m
  apply congrArg a
  apply congrArg e
  apply Subtype.ext
  change (1+(0:ℝ))/2 = 1/2
  norm_num

theorem colour : Colour_Stmt := by
  intro X ι _ _ _ U V S h local'
  choose a good using fun x : X => show ∃ i, x ∈ U → x ∈ V → x ∈ S i from by
    by_cases hu : x ∈ U
    · by_cases hv : x ∈ V
      · exact ⟨_,fun _ _ => (local' x hu hv).choose_spec.1⟩
      exact ⟨Classical.arbitrary _,fun _ h => (hv h).elim⟩
    exact ⟨Classical.arbitrary _,fun h => (hu h).elim⟩
  have eq (x : X) (hu : x ∈ U) (hv : x ∈ V) (i : ι) (hi : x ∈ S i) : a x = i :=
    (local' x hu hv).unique (good x hu hv) hi
  refine ⟨a,?_,eq⟩
  intro e u v
  let i := a (e 0)
  let W := e ⁻¹' S i
  have comp : Wᶜ = ⋃ j : {j : ι // j ≠ i}, e ⁻¹' S j.val := by
    ext t
    rw [mem_iUnion]
    constructor
    · intro ht
      have ne : a (e t) ≠ i := fun h' => ht (show e t ∈ S i by rw [← h']; exact good (e t) (u t) (v t))
      exact ⟨⟨_,ne⟩,good (e t) (u t) (v t)⟩
    rintro ⟨j,hj⟩ w
    exact j.property ((eq _ (u t) (v t) _ hj).symm.trans (eq _ (u t) (v t) _ w))
  have cl : IsClopen W := ⟨(h i).preimage e.continuous,isClosed_compl_iff.mp (by
    rw [comp]
    exact isClosed_iUnion_of_finite fun j => (h j.val).preimage e.continuous)⟩
  have all := cl.eq_univ (show W.Nonempty from ⟨0,good (e 0) (u 0) (v 0)⟩)
  exact eq _ (u 1) (v 1) i (show (1:I) ∈ W from all.symm ▸ mem_univ _)

end Frontier.RudolphColour8
end
