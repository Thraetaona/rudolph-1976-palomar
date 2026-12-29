module

public import Frontier.RudolphSurface6BArea.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6CPaths

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1
variable {Y k : Type} [TopologicalSpace Y] [Field k] {x y : Y} {S : Set Y}

def Along (S : Set Y) (a : Path x y) (g : Travel x) : Prop :=
  ∃ l : Path y y, (∀ t, l t ∈ S) ∧ cls ((a.trans l).trans a.symm) = g

def AtSite (S : Set Y) (g : Travel x) := ∃ y : Y, ∃ a : Path x y, Along S a g

/-- Every label is based by the same path to the site. -/
def Local (S : Set Y) (L : List (Dart (Travel x))) :=
  ∃ y ∈ S, ∃ a : Path x y, ∀ d ∈ L, Along S a d.1

def Reads (z : closed k Y) (u : Travel x →+ k) : Prop :=
  ∀ l : Path x x, u (cls l) = z.val l.toContinuousMap

abbrev Period_Stmt : Prop :=
  ∀ {Y k : Type} [TopologicalSpace Y] [Field k] (x : Y) (z : closed k Y),
    ∃ u : Travel x →+ k, Reads z u

abbrev Resident_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {x y : Y} {S : Set Y} (a : Path x y), y ∈ S →
    ∃ H : AddSubgroup (Travel x), ∀ g, g ∈ H ↔ Along S a g

/-- A paired itinerary, with all letters in a site, gives handles in that site.
The order of the letters also determines the exact alternating sum. -/
abbrev Local_Stmt : Prop :=
  ∀ {Y k : Type} [TopologicalSpace Y] [Field k] {x : Y} {S : Set Y}
    {L : List (Dart (Travel x))}, Local S L → Paired L → ∀ u v : Travel x →+ k,
    ∃ H : List (Travel x × Travel x), word H = walk id L ∧ 4 * H.length ≤ L.length ∧
      (H.map (det u v)).sum = area u v id L ∧
      ∀ p ∈ H, AtSite S p.1 ∧ AtSite S p.2

end Frontier.RudolphSurface6CPaths
end

