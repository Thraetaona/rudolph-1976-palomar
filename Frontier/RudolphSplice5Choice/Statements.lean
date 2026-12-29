module

public import Frontier.RudolphSplice5Body.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Refit Frontier.RudolphSplice5Shift Frontier.RudolphBook4Frame
  Frontier.RudolphAmbientPatch Frontier.RudolphAmbientSum
open scoped ContDiff
open Frontier.RudolphSplice5Body
namespace Frontier.RudolphSplice5Choice

def wheel (x : ℝ) := (Circle.exp x : ℂ)

def slopes (k : Loop) : Set ℂ :=
  (fun t => v k (wheel t) / (u k (wheel t) : ℂ)) '' { t | u k (wheel t) ≠ 0 }

abbrev Slopes_Stmt : Prop := ∀ {k}, Knot k → dimH (slopes k) ≤ 1

abbrev Good_Stmt : Prop := ∀ {k}, Knot k → ∃ w, Good k w

abbrev Coords_Stmt : Prop :=
  ∀ {k}, Knot k → ∀ z ∈ circle1,
    ContDiffAt ℝ ∞ (u k) z ∧ ContDiffAt ℝ ∞ (v k) z ∧ (u k z ≠ 0 ∨ v k z ≠ 0)

end Frontier.RudolphSplice5Choice
end
