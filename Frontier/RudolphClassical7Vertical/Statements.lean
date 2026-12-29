module

public import Frontier.RudolphClassical7Adjust.Proofs
public import Frontier.RudolphClassical7Dome.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome
namespace Frontier.RudolphClassical7Vertical

/-- Both positioned knots have the same parameter and image on a band around the equator. -/
def Slack (k : Loop) := Knot k ∧ ∀ z ∈ circle1,
  (|z.im| ≤ 1/2 → k z = standard z) ∧
  (0 < z.im → 0 < (k z).1.im) ∧ (z.im < 0 → (k z).1.im < 0)

def edge (z : ℂ) : ℂ := if 0 ≤ z.im then top z.re else conj (top z.re)
def vertical (k : Loop) (z : ℂ) : E :=
  if 0 < roof z.re then k (edge z) + (z.im - (edge z).im) • ((I,0) : E) else standard z

abbrev Prescribe_Stmt : Prop :=
  ∀ {k}, Slack k → Collar k (vertical k)

abbrev Vertical_Stmt : Prop :=
  ∀ {k d}, Slack k → Disk k d → ∃ b, Disk k b ∧ EqOn b k circle1 ∧
    (∀ z ∈ circle1, z.im = 0 → b =ᶠ[𝓝 z] standard) ∧
    ∀ s : ℝ, 0 < roof s → ∀ᶠ w in 𝓝 (top s),
      b w = k (top w.re) + (w.im - roof w.re) • ((I,0) : E)

end Frontier.RudolphClassical7Vertical
end

