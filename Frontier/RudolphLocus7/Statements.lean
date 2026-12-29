module

public import Frontier.RudolphDirection7.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
namespace Frontier.RudolphLocus7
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

open Frontier.RudolphDirection7
variable [Finite E] [Finite Q]

def centreSum {U : Set Y} (D : Capped i a v U P) (q : ZerothHomotopy (Space D.γ)) :=
  let _ : ∀ j c b, Fintype (CentersOf (P.actions j c b)) := fun j c b => Fintype.ofFinite (CentersOf (P.actions j c b))
  ∑ t : Center P, if ZerothHomotopy.mk (D.fixed t).val = q then
    Real.cot (Real.pi * RudolphEichler.turn P t) else 0

/-- A common choice of scale, including reversal of all orientations, is immaterial.
The fixed points are counted by component of the actual attachment. -/
def Fails (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y) (U : Set Y) (P : Points L f l p s r T Q) : Prop :=
  ∀ (D : Capped i a v U P) {d : C₂ (Space D.γ)} {η : LinearMap.BilinForm ℝ (H1 ℝ (Space D.γ))}
    (B : Blocks d η), Essential d →
    let u := pull ℝ (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_))
    ∀ J : H1 ℝ (Space D.γ) ≃ₗ[ℝ] H1 ℝ (Space D.γ),
    stationary B D.w (J.toLinearMap * u) = 0 →
    ∀ t : ℝ, ∃ q, RudolphCohom6Parts.next D.w q = q ∧
      directed (L.positive (L.root l))
        (t * LinearMap.trace ℝ _ (cut B q * (J.toLinearMap * u))) (centreSum D q)

abbrev Focus_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    [Finite E] [Finite Q] {U : Set Y},
    directed (L.positive (L.root l)) 0 (total L f P) → Fails i a v U P

abbrev Split_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    [Finite E] [Finite Q] {U : Set Y} (D : Capped i a v U P)
    {d : C₂ (Space D.γ)} {η : LinearMap.BilinForm ℝ (H1 ℝ (Space D.γ))}
    (B : Blocks d η), Essential d →
    (∑ q ∈ B.finite with RudolphCohom6Parts.next D.w q = q, centreSum D q) = total L f P

end Frontier.RudolphLocus7
end
