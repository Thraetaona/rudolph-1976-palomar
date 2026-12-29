module

public import Frontier.RudolphFailure6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphFailure6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
open Frontier.RudolphExamine6 Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X}



theorem failure : Failure_Stmt := by
  intro X Y E Q topX topY ae aq p s r n prime me T K M fk am mm L f l i a v P y A g test bad
  obtain ⟨D,C,b,_,_,_,_,_,ω,t,e,d,_,nd,_,sym,_,_,_,_,act,hd,pair,read,roster,close⟩ := test
  let b := LinearMap.BilinForm.congr e ω
  have n : b.Nondegenerate := by
    constructor
    · intro x h
      apply e.symm.injective
      rw [map_zero]
      apply nd.1
      intro y
      have r := h (e y)
      unfold b at r
      rw [LinearMap.BilinForm.congr_apply,LinearEquiv.symm_apply_apply] at r
      exact r
    intro x h
    apply e.symm.injective
    rw [map_zero]
    apply nd.2
    intro y
    have r := h (e y)
    unfold b at r
    rw [LinearMap.BilinForm.congr_apply,LinearEquiv.symm_apply_apply] at r
    exact r
  obtain ⟨B⟩ := blocks hd read
  obtain ⟨localND,off,transport⟩ := RudolphCohom6Blocks.detect n B

  refine ⟨D,C,d,b,B,hd,pair,read,n,localND,off,transport D.w ?_,roster,fun z => bad (close z)⟩
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  unfold b
  rw [← act,← act,LinearMap.BilinForm.congr_apply,LinearMap.BilinForm.congr_apply]
  simp only [LinearEquiv.symm_apply_apply,sym]

theorem separate : Separate_Stmt := by
  intro X Y E Q topX topY ae aq p s r n prime me T K M fk am mm L f l i a v P y A g test
  exact or_iff_not_imp_left.mpr (failure test)

end Frontier.RudolphFailure6
end
