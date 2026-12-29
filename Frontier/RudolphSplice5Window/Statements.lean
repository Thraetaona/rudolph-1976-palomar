module

public import Frontier.RudolphSplice5Strip.Proofs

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip
namespace Frontier.RudolphSplice5Window

/-- Exact equality on the idle side and the strip, measured both before
and after applying T. There is no constraint on the rest of the active side. -/
def Window (s t r : ℝ) (T : Chart) :=
  ∀ x ∈ solid r, s*(initial x).1.im ≤ t ∨ s*(T x).1.im ≤ t → T x = initial x

def joint (T U : Chart) (x : Point) : E :=
  if 0 ≤ (x.1:ℂ).im then T x else U x

def edgePoint (r : ℝ) (z : Circle) := Real.sqrt (1-r^2) • (z:ℂ)

abbrev Flat_Stmt : Prop :=
  ∀ {s t r : ℝ} {T}, 0 < r → r < 1 → Window s t r T → Flat s t (1-r^2) T r

abbrev Spherical_Stmt : Prop :=
  ∀ {t r : ℝ} {T U}, 0 < t → r < 1 → Tube T r → Tube U r →
    Window 1 t r T → Window (-1) t r U →
      Tube (joint T U) r ∧ Split T U (joint T U) r t (1-r^2)

end Frontier.RudolphSplice5Window
end
