module

public import Frontier.RudolphSense8F.Proofs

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
namespace Frontier.RudolphSense8G

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves Frontier.RudolphPhase
  Frontier.RudolphTowers Frontier.RudolphHelix

variable {i : C(Y,X)} {a : C(Circle,X)}

def shifted (p : ℕ) (s : Bool) (δ : ℝ) : C(ℝ,Circle) :=
  ⟨fun t => cis (δ + t / winding p s),by fun_prop⟩

/-- The entire transfer of every angle chain, in the coordinates of the
prescribed caps. The phase at zero is free but the orientation is forced.
Every point of every lifted circle is covered at its specified argument. -/
abbrev Angles_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Fintype G]
    {i : C(Y,X)} {T : G → C(Y,Y)}, Principal i T → ∀ L : Lifts i T,
    ∀ {a : C(Circle,X)}, Function.Injective a → ∀ {p : ℕ}, 0 < p →
    ∀ (s : Bool) (f : Part i a → C(Circle,Y)), (∀ h, Param p s h (f h)) →
    ∃ (u : G → Part i a) (δ : G → ℝ),
      (∀ g, cis (winding p s * δ g) = 1) ∧
      (∀ (t : ℝ) y, i y = a (cis t) ↔ ∃ g, f (u g) (shifted p s (δ g) t) = y) ∧
      ∀ w : C₁ ℝ, L.edge (push₁ a (push₁ cis w)) =
        ∑ g, push₁ (f (u g)) (push₁ (shifted p s (δ g)) w)

end Frontier.RudolphSense8G
end
