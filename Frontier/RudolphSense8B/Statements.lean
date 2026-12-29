module

public import Frontier.RudolphSense8A.Proofs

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
namespace Frontier.RudolphSense8B

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphSense8A

/-- Equality modulo chains supported away from a specified set,
allowing arbitrary choices of subdivisions and homologous representatives. -/
def Off (U : Set X) (a b : C₂ X) :=
  ∃ (v : C₂ ↥(Uᶜ : Set X)) (w : C₃ X), a - b = push₂ (inc Uᶜ) v + boundary3 w

/-- The cap keeps the same integral trim chain. The correction on the cover
can run through the closed bands and that on the cap through the closed disks. -/
def Replacement {A : Set Y} (γ : B → C(Circle,↥A)) (z : C₂ Y) (a : C₂ (Space γ)) :=
  ∃ u : C₂ ↥A, Off (interior A) z (push₂ (inc A) u) ∧
    Off ((base γ) '' {x | x.val ∈ interior A}) a (push₂ (attach γ) u)

abbrev Local_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {U : Set X} {a b : C₂ X}, Off U a b →
    ∀ x ∈ U, RudolphMove7.LocalEq a b x

abbrev Transfer_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Finite B]
    {A : Set Y} {γ : B → C(Circle,↥A)} (_C : Collar A γ) (J : Patch A γ)
    {d : C₂ (Space γ)} {ω : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))} (_L : Blocks d ω)
    {y z : C₂ Y} {a : C₂ (Space γ)}, boundary2 y = 0 → boundary2 d = 0 →
    boundary2 a = 0 → Retained J y d → Replacement γ z a →
    ∀ {c : Coordinates}, Matches c → ∀ m k : ℤ,
      (∀ x : Y × Circle, IsRelNull ∅ {x} (m • sweep c y - k • sweep c z)) →
      ∃ w, chainBoundary (Space γ × Circle) ℤ 3 w = m • sweep c d - k • sweep c a

end Frontier.RudolphSense8B
end
