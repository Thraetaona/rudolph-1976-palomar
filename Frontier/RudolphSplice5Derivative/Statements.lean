module

public import Frontier.RudolphSplice5Coordinates.Proofs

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
open Frontier.RudolphSplice5Choice
open Frontier.RudolphSplice5Coordinates
namespace Frontier.RudolphSplice5Derivative

def frame (k : Loop) (w z : ℂ) := fderiv ℝ (liftK k w) (z,0)

abbrev Formula_Stmt : Prop :=
  ∀ {k w}, Knot k → Good k w → ∀ z ∈ circle1,
    frame k w z (z,0) = k z ∧ frame k w z (I*z,0) = tangent k z ∧
    ∀ d, frame k w z (0,d) = RudolphSplice5Body.normal k w z d

abbrev Nonsingular_Stmt : Prop :=
  ∀ {k w}, Knot k → Good k w → ∀ z ∈ circle1, Function.Injective (frame k w z)

abbrev Bare_Stmt : Prop := Framing

end Frontier.RudolphSplice5Derivative
end
