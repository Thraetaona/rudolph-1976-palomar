module

public import Frontier.RudolphWeight9B.Proofs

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
namespace Frontier.RudolphWeight9C
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphCaps5Arcs Frontier.RudolphPhase


def arc (p : ℕ) (s : Bool) (j : ℕ) : Edge Circle :=
  ⟨fun t => cis (((j:ℝ) + t) / winding p s),by fun_prop⟩

def arcs (p : ℕ) (s : Bool) : C₁ Circle :=
  ∑ j : Fin p, of (arc p s j.val)

def positive (p : ℕ) (s : Bool) : C₁ Circle :=
  if s then arcs p s else -(arcs p s)

/-- The correction is a literal singular boundary for each choice of side.
In particular a reverse edge has not been identified with a negative generator. -/
abbrev Subdivision_Stmt : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ s, boundary1 (positive p s) = 0 ∧
    ∃ a : C₂ Circle, boundary2 a = positive p s - loop

abbrev Roots_Stmt : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ s, Function.Injective (fun j : Fin p => arc p s j.val 0) ∧
    ∀ t : ℝ, cis (winding p s * t) = 1 → ∃ j : Fin p, arc p s j.val 0 = cis t

end Frontier.RudolphWeight9C
end
