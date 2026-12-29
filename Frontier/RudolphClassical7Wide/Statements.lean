module

public import Frontier.RudolphClassical7Surgery.Proofs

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
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
namespace Frontier.RudolphClassical7Wide


def zoom (r : ℝ) (a : Loop) (z : ℂ) := r • a (r⁻¹ • z)

/-- A proper smooth embedding of an annulus in a round shell. Only the
boundary images are prescribed. In particular no collar or transversality
is imposed here, and the ends may be parametrized arbitrarily. -/
structure Band (k l : Loop) (r : ℝ) (a : Loop) : Prop where
  range : r ∈ Ioo (0:ℝ) 1
  smooth : SmoothNear (annulus r) a
  inj : InjOn a (annulus r)
  immersion : ∀ z ∈ annulus r, Function.Injective (fderiv ℝ a z)
  lower : ∀ z ∈ annulus r, r < ‖z‖ → r^2 < radiusSq (a z)
  upper : ∀ z ∈ annulus r, ‖z‖ < 1 → radiusSq (a z) < 1
  outer : a '' circle1 = k '' circle1
  inner : zoom r⁻¹ a '' circle1 = l '' circle1

def attach (r : ℝ) (d a : Loop) (z : ℂ) := if r < ‖z‖ then a z else zoom r d z

abbrev Rim_Stmt : Prop :=
  ∀ {k l r a}, Knot l → Band k l r a → Knot (zoom r⁻¹ a)

abbrev Cap_Stmt : Prop :=
  ∀ {k l r a d}, Knot k → Band k l r a → Disk (zoom r⁻¹ a) d →
    (∀ z ∈ circle1, d =ᶠ[𝓝 z] zoom r⁻¹ a) → Disk k (attach r d a)

abbrev Smooth_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Band k l r a →
    (∀ z ∈ circle1, 0 < outward (zoom r⁻¹ a) z) → (∃ d, Disk l d) → ∃ e, Disk k e

end Frontier.RudolphClassical7Wide
end

