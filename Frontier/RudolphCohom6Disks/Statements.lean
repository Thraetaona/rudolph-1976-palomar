module

public import Frontier.RudolphCohom6Identify.Proofs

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
namespace Frontier.RudolphCohom6Disks

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar

abbrev Lift_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [Finite B] [TopologicalSpace B] [DiscreteTopology B]
    {A : Set X} {γ : B → C(Circle,↥A)} (C : Collar A γ),
    ∃ F : C(B × Disc,Space γ), Function.Injective F ∧
      (∀ b z, F (b,z) = fill γ b z) ∧
      ∀ e : Edge ↥C.U, (∀ t, inc C.U (e t) ∈ Aᶜ) →
        ∃ d : Edge (B × Disc), F.comp d = ((attach γ).comp C.r).comp e

abbrev Fill_Stmt : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B],
    (∀ z : closed ℝ (B × Disc), z ∈ exacts ℝ (B × Disc)) ∧
    ∀ c : C₁ (B × Disc), boundary1 c = 0 → ∃ d : C₂ (B × Disc), boundary2 d = c

end Frontier.RudolphCohom6Disks
end
