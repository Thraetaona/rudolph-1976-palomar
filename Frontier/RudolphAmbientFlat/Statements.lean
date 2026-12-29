module

public import Frontier.RudolphAmbientArc.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientFlat

/-- Move the specified point of a parametrized knot to the south pole. -/
abbrev Pole_Stmt : Prop :=
  ∀ k, Knot k → ∃ b, Knot b ∧ Isotopic k b ∧ b (-I) = standard (-I)

/-- Make an entire open arc agree with the great circle, preserving its
native parameter. -/
abbrev Flat_Stmt : Prop :=
  ∀ k, Knot k → ∃ b, Knot b ∧ Isotopic k b ∧
    ∀ᶠ z in 𝓝 (-I), z ∈ circle1 → b z = standard z

end Frontier.RudolphAmbientFlat
end
