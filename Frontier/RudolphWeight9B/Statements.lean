module

public import Frontier.RudolphWeight9A.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9B
open Frontier.RudolphSense8F

open Frontier.RudolphCohom6Chain
variable {Y B : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}


def loop : C₁ Circle := of turn.toContinuousMap

/-- Signed integer coefficient at every cap, measured in the actual disk coordinate. -/
def Degrees [Fintype B] (γ : B → C(Circle,↥A)) (r : C₂ (Space γ)) (m : B → ℤ) : Prop :=
  ∃ (u : C₂ ↥A) (v : B → C₂ Disc) (g : C₃ (Space γ)),
    r - capped γ u v = boundary3 g ∧
    (∀ b, boundary2 (v b) = push₁ perim (m b • loop)) ∧
    boundary2 u = -(∑ b, push₁ (γ b) (m b • loop))

abbrev Degrees_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [T2Space Y] [Fintype B] {A : Set Y}
    {γ : B → C(Circle,↥A)}, Collar A γ → ∀ r : C₂ (Space γ), boundary2 r = 0 →
    ∃ m : B → ℤ, Degrees γ r m

end Frontier.RudolphWeight9B
end
