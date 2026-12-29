module

public import Frontier.RudolphZZNeat.Statements
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTube
open Frontier.RudolphSmooth Frontier.RudolphZZNeat Set
open scoped ContDiff
noncomputable section

/-- One global tube. The ambient chart has open source and target in ℂ².
Its restrictions identify both sides of the sphere and the entire disk. -/
structure Tube (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) : Prop where
  pos : 0 < r
  band : disk2 ×ˢ Metric.closedBall (0 : ℂ) r ⊆ e.source
  zero : ∀ z ∈ disk2, e (z,0) = d z
  ball : ∀ p ∈ e.source, e p ∈ ball4 ↔ p.1 ∈ disk2
  sphere : ∀ p ∈ e.source, e p ∈ sphere3 ↔ p.1 ∈ circle1
  section_iff : ∀ p ∈ e.source, e p ∈ d '' disk2 ↔ p.1 ∈ disk2 ∧ p.2 = 0
  smooth : ∀ p ∈ e.source, ContDiffAt ℝ 1 (⇑e) p ∧ Function.Injective (fderiv ℝ (⇑e) p)

abbrev Tube_Stmt : Prop :=
  ∀ k d, Neat k d → ∀ B : ℂ → ℂ →L[ℝ] E, (∀ z ∈ disk2, ContDiffAt ℝ ∞ B z ∧
    Function.Injective (fun p : E => fderiv ℝ d z p.1 + B z p.2)) →
      ∃ e r, Tube d e r

end
end Frontier.RudolphTube
