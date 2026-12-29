module

public import Frontier.RudolphSplice5Books.Proofs
public import Frontier.RudolphSurface7IWall.Proofs

@[expose] public section


set_option maxHeartbeats 1700000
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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
namespace Frontier.RudolphCrop7

/-- Points sufficiently far up the circle are fixed. The rest of that circle maps onto the chord. -/
def Tight (s t η A : ℝ) (f : ℂ → ℂ) :=
  Clips s t η A f ∧ ∀ u, normSq u = A →
    (η ≤ s*u.im → f u = u) ∧ (s*u.im ≤ η → s*(f u).im = η)

def RimStep (s t η r : ℝ) (T : Chart) (F : E → E) :=
  Half s t η (1-r^2) T r F ∧ ∀ z w,
    let u := edgePoint r z
    (η ≤ s*u.im → F (ray T (z,w) r) = ray T (z,w) r) ∧
    (s*u.im ≤ η → ∃ v, normSq v ≤ 1-r^2 ∧ s*v.im = η ∧ F (ray T (z,w) r) = leaf v w)

abbrev Cut_Stmt : Prop :=
  ∀ {s t η A : ℝ}, s^2 = 1 → t^2 < A → η < t → ∃ f, Tight s t η A f

abbrev Push_Stmt : Prop :=
  ∀ {s t η r : ℝ} {T : Chart}, s^2 = 1 → t^2 < 1-r^2 → η < t →
    0 < r → r < 1 → Tube T r → Window s t r T → ∃ F, RimStep s t η r T F

end Frontier.RudolphCrop7
end
