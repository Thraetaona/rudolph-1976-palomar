module

public import Frontier.RudolphPatch7.Proofs
public import Frontier.RudolphAcross7.Proofs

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
namespace Frontier.RudolphClose7
open Frontier.RudolphPatch7
abbrev Lift_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [DiscreteTopology B]
    {A : Set X} {γ : B → C(Circle,↥A)} (C : Patch A γ),
    ∃ F : C(B × Core,Space γ), Function.Injective F ∧
      (∀ b z, F (b,z) = disk γ b z) ∧
      ∀ e : Edge ↥C.U, (∀ t, inc C.U (e t) ∈ Aᶜ) →
        ∃ d : Edge (B × Core), F.comp d = C.f.comp e

abbrev Fill_Stmt : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [DiscreteTopology B],
    (∀ z : closed ℝ (B × Core), z ∈ exacts ℝ (B × Core)) ∧
    ∀ c : C₁ (B × Core), boundary1 c = 0 → ∃ d : C₂ (B × Core), boundary2 d = c
def Surgery (U V : Set X) (f : C(↥U,S)) {D : Type} [TopologicalSpace D] (F : C(D,S))
    (c : C₂ X) (d : C₂ S) : Prop :=
  ∃ (u : C₂ ↥U) (v : C₂ ↥V) (w : C₂ D), d = push₂ f u - push₂ F w ∧
    boundary2 (push₂ (inc U) u + push₂ (inc V) v) = 0 ∧
    (∃ b : C₃ X, boundary3 b = push₂ (inc U) u + push₂ (inc V) v - c) ∧
    (∀ z y : closed ℝ X, cup z y (push₂ (inc U) u + push₂ (inc V) v) = cup z y c) ∧
    push₁ f (boundary2 u) = push₁ F (boundary2 w)

abbrev Close_Stmt : Prop :=
  ∀ {X S D : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace D]
    (U V : Set X), IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ (f : C(↥U,S)) (F : C(D,S)), Function.Injective F →
    (∀ e : Edge ↥U, (∀ t, inc U (e t) ∈ V) → ∃ d : Edge D, F.comp d = f.comp e) →
    (∀ c : C₁ D, boundary1 c = 0 → ∃ d : C₂ D, boundary2 d = c) →
    ∀ c : C₂ X, boundary2 c = 0 →
      ∃ d : C₂ S, boundary2 d = 0 ∧ Surgery U V f F c d

end Frontier.RudolphClose7
end
