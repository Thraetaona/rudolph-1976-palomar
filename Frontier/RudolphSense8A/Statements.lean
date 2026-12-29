module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8A

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


/-- The coefficient of a second cycle is allowed to vanish.
The denominator is one and the same integer for all components of the cover. -/
abbrev Ratio_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [PathConnectedSpace X] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a b : C₂ X), boundary2 a = 0 → boundary2 b = 0 → Essential (L.tri a) →
    ∀ c : Coordinates, Matches c →
    ∃ m k : ℤ, k ≠ 0 ∧ ∀ x : Y × Circle, IsRelNull ∅ {x}
      (m • sweep c (L.tri a) - k • sweep c (L.tri b))

/-- A swept boundary is invisible to the original cup evaluation over any field. -/
abbrev Cups_Stmt : Prop :=
  ∀ {X F : Type} [TopologicalSpace X] [Field F] {c : Coordinates}, Matches c →
    ∀ {d z : C₂ X} (m k : ℤ),
    (∃ w, chainBoundary (X × Circle) ℤ 3 w = m • sweep c d - k • sweep c z) →
    ∀ u v : closed F X, m • cup u v d = k • cup u v z

end Frontier.RudolphSense8A
end
