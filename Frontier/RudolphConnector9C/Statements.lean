module

public import Frontier.RudolphConnector9A.Proofs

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
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
open Frontier.RudolphForest8
namespace Frontier.RudolphConnector9

/-- The clipping map agrees with the actual pushed rim on the entire chord. -/
def RimMap (s t η r : ℝ) (T : Chart) (F : E → E) (f : ℂ → ℂ) : Prop :=
  RimStep s t η r T F ∧ RudolphCrop7.Tight s t η (1-r^2) f ∧
  ∀ z w, s*(edgePoint r z).im ≤ η → F (ray T (z,w) r) = leaf (f (edgePoint r z)) w

abbrev Push_Stmt : Prop :=
  ∀ {s t η r : ℝ} {T : Chart}, s^2 = 1 → t^2 < 1-r^2 → η < t →
    0 < r → r < 1 → Tube T r → Window s t r T → ∃ F f, RimMap s t η r T F f

abbrev Fit_Stmt : Prop :=
  ∀ {T U : Chart} {r : ℝ}, Tube T r → Tube U r → r < 1/2 →
    Window 1 (1/4) r T → Window (-1) (1/4) r U →
    ∃ F G f g, RimMap 1 (1/4) (1/4/2) r T F f ∧ RimMap (-1) (1/4) (1/4/2) r U G g ∧
      Placement T U (joint T U) r r r F G (middle (1/4/2) (1-r^2))

abbrev Port_Stmt : Prop :=
  ∀ {s t η r : ℝ} {T : Chart} {F f}, 0 < r → r < 1 → RimMap s t η r T F f →
    ∀ v, normSq v ≤ 1-r^2 → s*v.im = η → ∃ z : Circle,
      f (edgePoint r z) = v ∧ ∀ w, F (ray T (z,w) r) = leaf v w

end Frontier.RudolphConnector9
end
