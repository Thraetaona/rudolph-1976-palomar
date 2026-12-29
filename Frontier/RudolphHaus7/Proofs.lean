module

public import Frontier.RudolphHaus7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphHaus7

open Frontier.RudolphCaps5Glue
theorem haus : Haus_Stmt := by
  intro B S _ _ γ
  have r : Continuous (radius γ) := by
    apply (quotient γ).continuous_iff.mpr
    refine continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma_iff.mpr ?_⟩
    intro b
    refine (show Continuous (fun z : Disc => ‖z.val‖) by fun_prop).congr ?_
    intro z
    change ‖z.val‖ = radius γ (fill γ b z)
    unfold RudolphCaps5Glue.fill
    split
    · rfl
    next h => exact le_antisymm z.property (le_of_not_gt h)
  refine ⟨r,⟨?_⟩⟩
  rintro ⟨x|⟨b,z⟩⟩ ⟨y|⟨c,w⟩⟩ ne
  · obtain ⟨ou,_,_,F,_,fix,h,_⟩ := RudolphCohom6Radial.collar γ
    let j := F.comp (inc (outer γ))
    obtain ⟨k,hk⟩ := descend j (attach γ) (closes γ).isEmbedding
      (fun u => h _ u.property)
    have eq (a : S) : k ⟨base γ a,trivial⟩ = a :=
      (closes γ).injective ((DFunLike.congr_fun hk _).trans (fix a))
    let x' : ↥(outer γ) := ⟨base γ x,trivial⟩
    let y' : ↥(outer γ) := ⟨base γ y,trivial⟩
    have kv : k x' ≠ k y' := by
      rw [show k x' = x from eq x,show k y' = y from eq y]
      exact fun h => ne (congrArg (base γ) h)
    obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅⟩ := separated_by_continuous k.continuous kv
    exact ⟨_,_,ou.isOpenMap_subtype_val u h₁,ou.isOpenMap_subtype_val v h₂,
      ⟨x',h₃,rfl⟩,⟨y',h₄,rfl⟩,disjoint_image_of_injective Subtype.val_injective h₅⟩
  · exact separated_by_continuous r w.property.ne'
  · exact separated_by_continuous r z.property.ne
  by_cases h : b = c
  · subst c
    exact separated_by_isOpenEmbedding (chart γ b) (fun e : z = w => ne (congrArg (disk γ b) e))
  exact ⟨_,_,(chart γ b).isOpen_range,(chart γ c).isOpen_range,⟨z,rfl⟩,⟨w,rfl⟩,
    Set.disjoint_left.mpr (fun _ ⟨_,e⟩ ⟨_,d⟩ => h (inject (e.trans d.symm)).1)⟩

lemma shift (z w : Core) : ∃ e : OpenPartialHomeomorph Core Core, z ∈ e.source ∧ e z = w := by
  have op : IsOpenEmbedding (Subtype.val : Core → ℂ) :=
    (show IsOpen {z : ℂ | ‖z‖ < 1} from isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal
  let _ : Nonempty Core := ⟨z⟩
  let i := op.toOpenPartialHomeomorph _
  let m := (Homeomorph.addRight (w.val-z.val)).toOpenPartialHomeomorph
  have e : m (i z) = i w := by
    change z.val + (w.val - z.val) = w.val
    abel
  refine ⟨(i.trans m).trans i.symm,⟨⟨trivial,trivial⟩,?_⟩,?_⟩
  · change m (i z) ∈ i.target
    rw [e]
    exact i.map_source trivial
  change i.symm (m (i z)) = w
  rw [e,i.left_inv trivial]

theorem thick : Thick_Stmt := by
  intro X B S _ _ _ _ _ γ M U ou f op cov hit
  let _ := (haus γ).2
  let _ := (glued γ).2.2.2
  have extend (p : Space γ) (hp : p ∈ range f) :
      ∃ i : OpenPartialHomeomorph (Space γ) X, p ∈ i.source := by
    obtain ⟨y,rfl⟩ := hp
    let _ : Nonempty ↥U := ⟨y⟩
    let e := op.toOpenPartialHomeomorph _
    let i := ou.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
    exact ⟨e.symm.trans i,e.map_source (show y ∈ e.source from trivial),trivial⟩
  apply RudolphThick5.charts M
  rintro ⟨p,z⟩
  suffices ∃ e : OpenPartialHomeomorph (Space γ) X, p ∈ e.source by
    obtain ⟨e,h⟩ := this
    exact ⟨e.prod (OpenPartialHomeomorph.refl Circle),h,trivial⟩
  rcases p with ⟨x|⟨b,t⟩⟩
  · exact extend _ (cov ⟨x,rfl⟩)
  obtain ⟨w,hw⟩ := hit b
  obtain ⟨i,hi⟩ := extend _ hw
  let _ : Nonempty Core := ⟨t⟩
  let j := (chart γ b).toOpenPartialHomeomorph _
  obtain ⟨e,he,eq⟩ := shift t w
  refine ⟨j.symm.trans (e.trans (j.trans i)),j.map_source (show t ∈ j.source from trivial),?_⟩
  change j.symm (j t) ∈ (e.trans (j.trans i)).source
  rw [j.left_inv trivial]
  exact ⟨he,trivial,by change j (e t) ∈ i.source; rw [eq]; exact hi⟩

end Frontier.RudolphHaus7
end
