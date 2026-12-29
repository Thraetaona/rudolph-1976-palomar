module

public import Frontier.RudolphRealize7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
namespace Frontier.RudolphRealize7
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
open Frontier.RudolphFrame6 Frontier.RudolphFailure6

open Frontier.RudolphFull6 Frontier.RudolphPatch7 Frontier.RudolphRetain7
  Frontier.RudolphActual7 Frontier.RudolphReturn7J Frontier.RudolphReturn7N
  Frontier.RudolphCross5 Canon


theorem augment : Augment_Stmt := by
  intro X Y E Q topX topY ae aq p s r n prime me T K M fk am mm L f l i a v P _ _ y A g cov sc split pol band th hy nz pres test
  obtain ⟨D,C,b,rd,nd0,eq,iso,fd,ω,t,e,d₀,desc,nd,skew,sym,ord,lag,js,he,act,hd₀,pair,read₀,roster,close⟩ := test
  refine ⟨D,C,b,rd,nd0,eq,iso,fd,ω,t,e,d₀,desc,nd,skew,sym,ord,lag,js,he,act,hd₀,pair,read₀,close,?_⟩
  let _ := D.finite
  obtain ⟨J⟩ : Nonempty (Patch _ D.γ) := by
    let _ : TopologicalSpace (RudolphCaps5Moves.Keys i a) := ⊥
    let _ : DiscreteTopology (RudolphCaps5Moves.Keys i a) := ⟨rfl⟩
    exact RudolphPatch7.patch C.closed (band D).some
  obtain ⟨d,hd,pa,hq⟩ := RudolphRetain7.evaluate J C.closed y hy
  have ret := retain J C.closed th nz hd pa
  obtain ⟨q,rq,_,_⟩ := RudolphPageCups.form ℝ _ d hd
  let Z := i ⁻¹' A
  have lift (x : H1 ℝ (Space D.γ)) (u : H1 ℝ Y) (hu : u ∈ vanishing Zᶜ)
      (h : pull ℝ (inc Z) u = pull ℝ (attach D.γ) x) :
      e.symm x = projection b _ ⟨u,eq.ge hu⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply RudolphCohom6Restrict.mono D.γ
    rw [he]
    exact h.symm
  have read : reads d (LinearMap.BilinForm.congr e ω) := by
    intro z w
    obtain ⟨u,hu,h,h'⟩ := hq b q rd rq (Submodule.Quotient.mk z)
    obtain ⟨v,hv,j,o⟩ := h' (Submodule.Quotient.mk w)
    rw [LinearMap.BilinForm.congr_apply,lift _ _ hu h,lift _ _ hv j,desc.1,← rq,o]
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

  obtain ⟨fin,_,ls⟩ := roster split
  obtain ⟨I,hi⟩ := RudolphFull6.complete _ fin B.finite off
  refine ⟨J,d,B,hd,ret,read,n,RudolphMove7.invariant C J B hy hd ret v D.w pres D.onBase,
    ?_,transport D.w ?_,fin,RudolphReturn7N.geometry D cov sc pol C fin,ls,I,hi,?_⟩
  · intro q
    have full := RudolphComponent7.full B ret.2.2.2.1 q
    exact ⟨full.1,localND q,RudolphComponent7.meet C J B ret.2.2.2.1 q,full.2⟩
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    unfold b
    rw [← act,← act,LinearMap.BilinForm.congr_apply,LinearMap.BilinForm.congr_apply]
    simp only [LinearEquiv.symm_apply_apply,sym]
  intro θ
  obtain ⟨R,use⟩ := ls I θ
  exact ⟨R,use,fun H _ F => close ⟨I,R,H,RudolphFrame6.frame F⟩⟩

end Frontier.RudolphRealize7
end
