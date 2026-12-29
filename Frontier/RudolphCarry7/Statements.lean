module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs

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
namespace Frontier.RudolphCarry7

/-- The subdivision correction must be a boundary, even after crossing with a circle. -/
abbrev Carry_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {c : Coordinates}, Matches c →
    ∀ b : C₃ X, ∃ u, chainBoundary (X × Circle) ℤ 3 u = sweep c (boundary3 b)

abbrev Split_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ y : C₂ X, boundary2 y = 0 →
    ∃ (u : C₂ ↥U) (v : C₂ ↥V),
      let a := push₂ (inc U) u + push₂ (inc V) v
      boundary2 a = 0 ∧ (∃ b : C₃ X, boundary3 b = a - y) ∧
      (∀ z w : closed ℝ X, cup z w a = cup z w y) ∧ (Essential y → Essential a)

end Frontier.RudolphCarry7
end
