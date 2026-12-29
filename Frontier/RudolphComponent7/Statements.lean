module

public import Frontier.RudolphRetain7.Proofs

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
namespace Frontier.RudolphComponent7

open Frontier.RudolphCohom6Parts Frontier.RudolphPatch7 Frontier.RudolphRetain7
open Frontier.RudolphCohom6Blocks

abbrev Full_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {b : LinearMap.BilinForm ℝ (H1 ℝ X)}
    (L : Blocks d b), Essential d → ∀ q : ZerothHomotopy X, q ∈ L.finite ∧
      ∀ x ∈ part q, ∀ c : Coordinates, Matches c → ∀ t : Circle,
        ¬ IsRelNull ∅ {(x,t)} (sweep c (push₂ (inc (part q)) (L.cycle q)))

abbrev Interior_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [Finite B] {A : Set X}
    {γ : B → C(Circle,↥A)} (_C : Collar A γ) (_J : Patch A γ)
    {d : C₂ (Space γ)} {b : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))} (_L : Blocks d b),
    Essential d → ∀ q : ZerothHomotopy (Space γ),
      ∃ a : A, a.val ∈ interior A ∧ base γ a ∈ part q

end Frontier.RudolphComponent7
end
