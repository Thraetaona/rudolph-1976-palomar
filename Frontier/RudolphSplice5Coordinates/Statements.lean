module

public import Frontier.RudolphSplice5Choice.Proofs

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
namespace Frontier.RudolphSplice5Coordinates

def dir (z : ℂ) := ‖z‖⁻¹ • z

def mass (k : Loop) (w z d : ℂ) := alpha k w z d ^ 2 + normSq (beta k w z d)

def size (k : Loop) (w : ℂ) (p : E) := mass k w (dir p.1) p.2

def liftK (k : Loop) (w : ℂ) (p : E) : E :=
  emit (k (dir p.1)) ((↑(Real.sqrt (1-size k w p) * ‖p.1‖) : ℂ) +
    (alpha k w (dir p.1) p.2 : ℂ)*I) (beta k w (dir p.1) p.2)

abbrev Ambient_Stmt : Prop :=
  ∀ {k w}, Knot k → Good k w → ∀ p ∈ Core,
    liftK k w p = k p.1 ∧
      ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (liftK k w) x ∧
        (liftK k w x ∈ sphere3 ↔ x.1 ∈ circle1)

abbrev Idle_Stmt : Prop :=
  ∀ {s k w}, FreeSide s k → Good k w → ∀ p ∈ Core, s*p.1.im ≤ 3/8 →
    liftK k w =ᶠ[𝓝 p] RudolphSplice5Germ.base

end Frontier.RudolphSplice5Coordinates
end
