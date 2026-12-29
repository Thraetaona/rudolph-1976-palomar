module

public import Frontier.RudolphSense8C.Proofs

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
namespace Frontier.RudolphSense8D

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphSense8B

/-- One integral cycle on a principal cover and the retained cycle on its caps.
Only a boundary matching on the trim is required, with no orientation data for
the capped components. The comparison is simultaneous for all cup pairs. -/
abbrev Compare_Stmt : Prop :=
  ∀ {X Y G B : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [PathConnectedSpace X] [AddGroup G] [Finite G] [Finite B]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a : C₂ X), boundary2 a = 0 → Essential (L.tri a) →
    ∀ {A : Set X}, Aᶜ.Nonempty →
    ∀ {γ : B → C(Circle,↥(p ⁻¹' A))} (_C : Collar (p ⁻¹' A) γ) (J : Patch (p ⁻¹' A) γ)
    {d : C₂ (Space γ)} {ω : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))} (_M : Blocks d ω),
    boundary2 d = 0 → Retained J (L.tri a) d →
    ∀ (u : C₂ ↥(p ⁻¹' A)) (b : C₂ ↥((interior A)ᶜ : Set X)),
    push₁ (inc (p ⁻¹' A)) (boundary2 u) = -L.edge (push₁ (inc (interior A)ᶜ) (boundary2 b)) →
    ∀ r : C₂ (Space γ), boundary2 r = 0 →
    Off ((base γ) '' {x | x.val ∈ interior (p ⁻¹' A)}) r (push₂ (attach γ) u) →
    ∃ m k : ℤ, k ≠ 0 ∧ ∀ z w : closed ℝ (Space γ), m • cup z w d = k • cup z w r

/-- Arbitrary corrections carried by a prescribed closed subset are admissible. -/
abbrev Away_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y,X)) (U : Set X),
    (∀ y, f y ∉ U) → ∀ (a b : C₂ X) (u : C₂ Y), a = b + push₂ f u → Off U a b

end Frontier.RudolphSense8D
end
