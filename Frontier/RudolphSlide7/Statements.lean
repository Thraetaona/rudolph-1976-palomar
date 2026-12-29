module

public import Frontier.RudolphCrop7.Proofs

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
namespace Frontier.RudolphSlide7

def leveled (s r : ℝ) (T : Chart) (w z : Circle) : E :=
  if 0 ≤ s*(z:ℂ).im then ray T (z,w) r else leaf ((edgePoint r z).re : ℂ) w

def Within (η A : ℝ) (w : Circle) (S : Set E) := ∀ v ∈ Strip η A, leaf v w ∈ S

def arc (a b : ℂ) (t : I) := (1-t.val) • a + t.val • b

abbrev Arc_Stmt : Prop :=
  ∀ {η A : ℝ} {a b}, a ∈ Strip η A → b ∈ Strip η A → ∀ t, arc a b t ∈ Strip η A

/-- The normalized inactive semicircle is the same diameter for both halves, traversed oppositely. -/
abbrev Slide_Stmt : Prop :=
  ∀ {s t η r : ℝ} {T : Chart} {F : E → E}, s^2 = 1 → 0 < η → η < t → r < 1 →
    Tube T r → Window s t r T → RimStep s t η r T F →
    ∀ {w} {S : Set E}, Within η (1-r^2) w S → ∀ l : C(Circle,↥S),
    (∀ z, (l z).val = F (ray T (z,w) r)) →
    ∃ q : C(Circle,↥S), l.Homotopic q ∧ ∀ z, (q z).val = leveled s r T w z

end Frontier.RudolphSlide7
end
