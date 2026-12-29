module

public import Frontier.RudolphConnector9H.Proofs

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


open Frontier.RudolphCollar8 Frontier.RudolphDiskExterior Frontier.RudolphMeridianLog
def Linked9 {m : ℕ} {P : Type} [TopologicalSpace P] (W : Fin m → Chart) (e : Local) (a : ℝ) (s : Bool)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) : Prop :=
  ∃ (l : Fin m → C(Circle,P)) (r : C(Circle,P)) (U : C(Ann,P)) (b : Bool),
    Roots W i j l ∧ Ordered l r ∧ (∀ z, U (0,z) = r z) ∧
      RudolphCollar8.Tight e a j (fun z => U (1,z)) b s ∧
      Planar l ⟨fun z => U (1,z),by fun_prop⟩

abbrev Recover_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {e a s} {P : Type} [TopologicalSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Linked9 W e a s i j → RudolphGate8.Linked W e a s i j

abbrev Layout_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k}, Grove9 W k → (∀ u, Ready (W u) (1/4)) →
    ∀ {d e r}, Disk k d → RudolphTube.Tube d e r →
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < r ∧
      ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
        (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)), Layout W e a s ↥S i j ∧ Linked9 W e a s i j

end Frontier.RudolphConnector9
end
