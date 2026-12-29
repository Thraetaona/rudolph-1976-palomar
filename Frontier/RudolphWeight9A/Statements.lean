module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs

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
namespace Frontier.RudolphWeight9A
open Frontier.RudolphSense8F

variable {Y B : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}


/-- Integral radial excision works for every cycle on the actual capped space.
No separation, connectedness, embeddedness or lift hypothesis on the rims. -/
abbrev Split_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [Fintype B] {A : Set Y}
    (γ : B → C(Circle,↥A)) (r : C₂ (Space γ)), boundary2 r = 0 →
    ∃ (u : C₂ ↥A) (v : B → C₂ Disc) (g : C₃ (Space γ)),
      r - capped γ u v = boundary3 g

end Frontier.RudolphWeight9A
end
