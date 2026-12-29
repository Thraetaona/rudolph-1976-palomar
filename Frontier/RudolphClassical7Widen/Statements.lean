module

public import Frontier.RudolphClassical7Wide.Proofs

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold Frontier.RudolphClassical7Piece
open Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Wide
open scoped NNReal
namespace Frontier.RudolphClassical7Widen


/-- Convex interpolation of squared radii, preserving both boundary maps. -/
def adjust (a : Loop) (t : ℝ) (z : ℂ) :=
  Real.sqrt ((1-t)+t*normSq z/radiusSq (a z)) • a z

abbrev Neaten_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Band k l r a → ∀ᶠ t in 𝓝[>] (0:ℝ),
    Band k l r (adjust a t) ∧ ∀ z ∈ circle1, 0 < outward (zoom r⁻¹ (adjust a t)) z

abbrev Transfer_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Band k l r a → (∃ d, Disk l d) → ∃ e, Disk k e

abbrev Free_Stmt : Prop :=
  ∀ {k}, Knot k → (value k = 0 ↔ ∃ r a, Band k standard r a)

abbrev Difference_Stmt : Prop :=
  ∀ {a b}, Knot a → Knot b → (value a = value b ↔
    ∃ c, Plus a (Frontier.RudolphSmooth.inverse b) c ∧ ∃ r d, Band c standard r d)

end Frontier.RudolphClassical7Widen
end

