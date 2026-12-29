module

public import Frontier.RudolphCohom6Identify.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Identify

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface

theorem comparison : Range_Stmt := by
  intro X B _ A γ b eq
  let J := vanishing A
  let r := (pull ℝ (inc A)).comp (b.orthogonal J).subtype
  let s := (cuts b J).liftQ r (show cuts b J ≤ LinearMap.ker r from fun _ h => h)
  have inj : Function.Injective s := by
    apply (injective_iff_map_eq_zero _).2
    intro x
    obtain ⟨u,rfl⟩ := (cuts b J).mkQ_surjective x
    intro hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have im : LinearMap.range s = LinearMap.range (pull ℝ (attach γ)) := by
    rw [eq]
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨y,rfl⟩ := (cuts b J).mkQ_surjective u
      exact ⟨y.val,y.property,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨projection b J ⟨y,hy⟩,rfl⟩
  let l := LinearEquiv.ofInjective (pull ℝ (attach γ)) (RudolphCohom6Restrict.mono γ)
  let t := (LinearEquiv.ofInjective s inj).trans (LinearEquiv.ofEq _ _ im)
  refine ⟨t.trans l.symm,fun x => ?_⟩
  exact congrArg Subtype.val (l.apply_symm_apply (t (projection b J x)))

theorem identify : Identify_Stmt := by
  intro X Y E Q _ _ _ _ _ _ p s r n _ _ T K M _ _ _ L f l i a v P A D C c mc thick y hy nz b rd ω t desc
  let _ := D.finite
  obtain ⟨eq,h⟩ := RudolphCohom6Collar.cover C mc thick y hy nz b rd
  obtain ⟨e,he⟩ := comparison b h
  have maps : MapsTo v A A := (RudolphMarked5.period D).1
  have other : MapsTo v Aᶜ Aᶜ := by
    intro x hx hv
    obtain ⟨⟨u|⟨b,z⟩⟩,hu⟩ := D.w.surjective (base D.γ ⟨v x,hv⟩)
    · obtain ⟨w,hw,ew⟩ := D.onBase u
      have e : w = ⟨v x,hv⟩ := (closes D.γ).injective (hw.symm.trans hu)
      have ex : x = u.val := v.injective ((congrArg Subtype.val e).symm.trans ew)
      exact hx (ex.symm ▸ u.property)
    change D.w (disk D.γ b z) = _ at hu
    rw [D.discs] at hu
    cases hu
  let V : C(Y,Y) := ⟨v,v.continuous⟩
  let W : C(RudolphCaps5Glue.Space D.γ,RudolphCaps5Glue.Space D.γ) := ⟨D.w,D.w.continuous⟩
  let g : C(↥A,↥A) := ⟨fun x => ⟨v x.val,maps x.property⟩,
    (v.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let k : C(↥Aᶜ,↥Aᶜ) := ⟨fun x => ⟨v x.val,other x.property⟩,
    (v.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have sq : W.comp (attach D.γ) = (attach D.γ).comp g := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨w,hq,ew⟩ := D.onBase x
    exact hq.trans (congrArg (base D.γ) (Subtype.ext ew))
  refine ⟨e,he,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := (cuts b (vanishing A)).mkQ_surjective x
  have sub : pull ℝ V z.val ∈ b.orthogonal (vanishing A) := by
    have hz : z.val ∈ vanishing Aᶜ := by rw [← eq]; exact z.property
    apply eq.ge
    change pull ℝ (inc Aᶜ) (pull ℝ V z.val) = 0
    rw [← LinearMap.comp_apply,compose,show V.comp (inc Aᶜ) = (inc Aᶜ).comp k from rfl,
      ← compose,LinearMap.comp_apply,show pull ℝ (inc Aᶜ) z.val = 0 from hz,map_zero]
  let d : b.orthogonal (vanishing A) := ⟨_,sub⟩
  apply RudolphCohom6Restrict.mono D.γ
  rw [desc.2 z d rfl,he]
  change pull ℝ (inc A) (pull ℝ V z.val) =
    pull ℝ (attach D.γ) (pull ℝ W (e (projection b _ z)))
  rw [← LinearMap.comp_apply,compose,← LinearMap.comp_apply,compose,sq,← compose ℝ g,
    LinearMap.comp_apply,he,← LinearMap.comp_apply,compose]
  rfl

end Frontier.RudolphCohom6Identify
end
