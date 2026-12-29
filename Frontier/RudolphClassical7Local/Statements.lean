module

public import Frontier.RudolphSplice5Derivative.Proofs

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

namespace Frontier.RudolphClassical7Local

/-- The slope need be transverse only at the chosen parameter. -/
def At (k : Loop) (w z : ℂ) := w ≠ 0 ∧ drift k w z ≠ 0

abbrev Local_Stmt : Prop :=
  ∀ {k w z}, Knot k → z ∈ circle1 → At k w z → Function.Injective (frame k w z)

abbrev Chart_Stmt : Prop :=
  ∀ {k}, Knot k → ∀ (w : ℂ) z, z ∈ circle1 →
    ∀ᶠ x in 𝓝 ((z,0):E), ContDiffAt ℝ ∞ (liftK k w) x ∧
      (liftK k w x ∈ sphere3 ↔ x.1 ∈ circle1)

abbrev Standard_Stmt : Prop :=
  ∀ {k w}, Knot k → w ≠ 0 → ∀ z ∈ circle1,
    (∀ᶠ y in 𝓝 z, y ∈ circle1 → k y = standard y) →
    ∀ d : ℂ, liftK k w (z,d) = Frontier.RudolphSplice5Germ.base (z,d)

end Frontier.RudolphClassical7Local
end

