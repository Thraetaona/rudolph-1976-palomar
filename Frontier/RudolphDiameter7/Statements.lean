module

public import Frontier.RudolphSlide7.Proofs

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
namespace Frontier.RudolphDiameter7

def ProductLaw {S : Set E} (l m n : C(Circle,↥S)) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (f : C(↥S,Y)) {y : Y} (a : ∀ z, Path y z),
    ∃ u v, Free (valueAt a (f.comp l)) u ∧ Free (valueAt a (f.comp m)) v ∧
      valueAt a (f.comp n) = u + v

abbrev Split_Stmt : Prop :=
  ∀ {t r : ℝ} {T U : Chart}, 0 < t → 0 < r → r < 1 →
    Window 1 t r T → Window (-1) t r U → ∀ {S : Set E} {w} {l m n : C(Circle,↥S)},
    (∀ z, (l z).val = leveled 1 r T w z) → (∀ z, (m z).val = leveled (-1) r U w z) →
    (∀ z, (n z).val = ray (joint T U) (z,w) r) →
    ∀ {Y : Type} [TopologicalSpace Y] (f : C(↥S,Y)) {y : Y} (a : ∀ z, Path y z),
      valueAt a (f.comp n) = valueAt a (f.comp l) + valueAt a (f.comp m)

abbrev Join_Stmt : Prop :=
  ∀ {t η r : ℝ} {T U : Chart} {F G : E → E}, 0 < η → η < t → r < 1 →
    Tube T r → Tube U r → Window 1 t r T → Window (-1) t r U →
    RimStep 1 t η r T F → RimStep (-1) t η r U G →
    ∀ {S : Set E} {w}, Within η (1-r^2) w S → ∀ {l m n : C(Circle,↥S)},
    (∀ z, (l z).val = F (ray T (z,w) r)) → (∀ z, (m z).val = G (ray U (z,w) r)) →
    (∀ z, (n z).val = ray (joint T U) (z,w) r) → ProductLaw l m n

end Frontier.RudolphDiameter7
end
