module

public import Frontier.RudolphSplice5Corridor.Proofs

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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
open Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Window
namespace Frontier.RudolphSplice5Turn

/-- A smooth change of framing, fixed on an open neighborhood of the
whole inactive arc. The beta values on the circle are actual units. -/
def Turn (s : ℝ) (β : C(Circle,Circle)) :=
  ∃ b : ℂ → ℂ, (∀ z : Circle, b z = (β z:ℂ)) ∧
    ∀ z ∈ circle1, (∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ b u) ∧
      (s*z.im ≤ 1/2 → ∀ᶠ u in 𝓝 z, b u = 1)

abbrev Split_Stmt : Prop :=
  ∀ f : C(Circle,Circle), ∃ (n : ℤ) (g : C(Circle,ℝ)),
    ∀ z, f z = z^n * Circle.exp (g z)

abbrev Turn_Stmt : Prop :=
  ∀ {s : ℝ}, s^2 = 1 → ∀ f : C(Circle,Circle),
    ∃ (β : C(Circle,Circle)) (v : C(Circle,ℝ)),
      Turn s β ∧ ∀ z, Circle.exp (v z) = β z * f z

end Frontier.RudolphSplice5Turn
end
