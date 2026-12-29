module

public import Frontier.RudolphConnector9J.Proofs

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


open scoped OnePoint
open Frontier.RudolphCapPage

def poleAt (z : ℂ) : OnePoint ℂ := if z = 0 then (OnePoint.infty : OnePoint ℂ) else ↑z⁻¹

def mirror (b : Bool) (z : ℂ) : ℂ := if b then z else conj z

abbrev Pole_Stmt : Prop :=
  Continuous poleAt ∧ Function.Injective poleAt ∧ poleAt 0 = (OnePoint.infty : OnePoint ℂ) ∧
    ∀ z : ℂ, z ≠ 0 → poleAt z = (↑z⁻¹ : OnePoint ℂ)

abbrev Outside_Stmt : Prop :=
  ∀ b : Bool, ∃ v : C(↥disk2,OnePoint ℂ), Function.Injective v ∧
    (∀ z, v z = poleAt (mirror b z.val)) ∧
    (∀ z : Circle, v (unit z) = (↑(RudolphCapPage.orient b z : ℂ) : OnePoint ℂ)) ∧
    ∀ y : OnePoint ℂ, (∃ z : CoreD, v (closed z) = y) ↔
      ¬ (∃ z : ℂ, ‖z‖ ≤ 1 ∧ (↑z : OnePoint ℂ) = y)

abbrev Interpolate_Stmt : Prop :=
  ∀ {m : ℕ} {u : Fin m → ℝ}, Function.Injective u →
    ∀ v : Fin m → ℝ, ∃ f : C(ℝ,ℝ), ∀ j, f (u j) = v j

abbrev PlacePoints_Stmt : Prop :=
  ∀ {m : ℕ} {x y : Fin m → ℂ}, Function.Injective x → Function.Injective y →
    ∃ h : ℂ ≃ₜ ℂ, ∀ j, h (x j) = y j

end Frontier.RudolphConnector9
end
