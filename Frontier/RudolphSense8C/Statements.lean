module

public import Frontier.RudolphSense8B.Proofs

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
namespace Frontier.RudolphSense8C

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


/-- A transfer on the removed region suffices. There is no deck symmetry
assumption on the chain supported by the trim, or connectedness assumption
on the cover. -/
abbrev Orbit_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [PathConnectedSpace X] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a b : C₂ X) (A : Set X), Aᶜ.Nonempty →
    ∀ u : C₂ ↥(p ⁻¹' A), boundary2 a = 0 → Essential (L.tri a) →
    push₁ (inc (p ⁻¹' A)) (boundary2 u) = -L.edge (boundary2 b) →
    ∀ c : Coordinates, Matches c →
    ∃ m k : ℤ, k ≠ 0 ∧ ∀ x : Y × Circle, IsRelNull ∅ {x}
      (m • sweep c (L.tri a) - k • sweep c (push₂ (inc (p ⁻¹' A)) u + L.tri b))

/-- Support of all lifts, including the closed annuli. -/
abbrev Support_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → ∀ (L : Lifts p T) (U : Set X)
    (a : C₂ ↥U), ∃ v : C₂ ↥(p ⁻¹' U), L.tri (push₂ (inc U) a) = push₂ (inc (p ⁻¹' U)) v

end Frontier.RudolphSense8C
end
