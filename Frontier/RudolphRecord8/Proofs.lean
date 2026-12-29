module

public import Frontier.RudolphRecord8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
namespace Frontier.RudolphRecord8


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

open Frontier.RudolphRealize7 Frontier.RudolphDiagonal7 Frontier.RudolphFixed7

open Frontier.RudolphStationary7 Frontier.RudolphDirection7 Frontier.RudolphMesh8
theorem centers : Center_Stmt := by
  intro E Q _ _ p s r n hp _ T K M _ _ _ L f l P _ _
  let _ : ∀ j c b, Fintype (CentersOf (P.actions j c b)) :=
    fun j c b => Fintype.ofFinite (CentersOf (P.actions j c b))
  dsimp only
  unfold Center
  rw [Fintype.sum_sigma]
  unfold RudolphZSurface.total
  rw [← Finset.sum_coe_sort (returning L f l)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  rfl

theorem block : Block_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P y A _ _ real sign
  obtain ⟨D,C,b,rd,nd0,eq,iso,fd,ω,t,e,d₀,desc,nd,skew,sym,ord,lag,js,he,act,hd₀,pair,read₀,close,
    J,d,B,hd,ret,read,nη,inv,all,trans,fin,geo,ls,Z,I,hz,comm,moved,stationary,hi,roster⟩ := real
  let _ := fd
  let η := LinearMap.BilinForm.congr e ω
  let u := pull ℝ (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_))
  have zero : RudolphTrace8A.Reads η u 0 := by
    obtain ⟨j,c,z⟩ := js
    refine ⟨_,_,_,fd,ω,t,e.symm.toLinearMap,j,e.symm.surjective,nd,c,fun _ _ => rfl,?_,z⟩
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    change t (e.symm (e x)) = e.symm (u (e x))
    rw [← act,e.symm_apply_apply,e.symm_apply_apply]
  refine ⟨D,C,b,rd,nd0,eq,iso,fd,ω,t,e,d₀,desc,nd,skew,sym,ord,lag,js,he,act,hd₀,pair,read₀,close,
    J,d,B,hd,ret,read,nη,inv,all,trans,zero,?_,fin,geo,ls,Z,I,hz,comm,moved,stationary,hi,roster⟩
  intro tiling
  let _ : ∀ j c b, Fintype (CentersOf (P.actions j c b)) :=
    fun j c b => Fintype.ofFinite (CentersOf (P.actions j c b))
  have bad := RudolphMesh8.mesh read zero tiling
  rw [centers] at bad
  rw [bad] at sign
  unfold directed at sign
  split at sign <;> exact lt_irrefl _ sign

end Frontier.RudolphRecord8
end
