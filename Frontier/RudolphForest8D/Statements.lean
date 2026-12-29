module

public import Frontier.RudolphForest8C.Proofs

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
namespace Frontier.RudolphForest8

def row (q : C(Torus,Circle)) : C(Circle,Circle) :=
  ⟨fun t => q (1,t),by fun_prop⟩

def rowNormal (f : Local) (a : ℝ) (v : C(Circle,Circle)) :=
  ∀ w, v w = direction (f (tip (1,w) a)).2

abbrev Sense_Stmt : Prop :=
  ∀ s, ∀ g : C(Circle,Circle), (∀ z, g z = RudolphCapPage.orient s z) →
    (ContinuousMap.id Circle).Homotopic g → s = false

abbrev Angular_Stmt : Prop :=
  ∀ {k h e}, Lamp k h → Lamp k e → let f := (h.trans e.symm).symm
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      (∀ q : C(Torus,Circle), (∀ z w, (q (w,z):ℂ) = (f (tip (z,w) a)).1) →
        (ContinuousMap.id Circle).Homotopic (row q)) ∧
      ∀ v, rowNormal f a v → (ContinuousMap.id Circle).Homotopic v

abbrev Positive_Stmt : Prop :=
  ∀ (q : C(Torus,Circle)), Fiberwise q → Untwisted q →
    (ContinuousMap.id Circle).Homotopic (row q) → ∃ A, Straightens q false A

end Frontier.RudolphForest8
end
