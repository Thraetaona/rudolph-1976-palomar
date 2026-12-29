module

public import Frontier.RudolphForest8D.Proofs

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

def RightBridge (T : Chart) (R : ℝ) (e : Local) (a : ℝ)
    (j : C(Ann × Circle,E)) (q : C(Torus,Circle)) :=
  Bridge T R e a j q ∧ (ContinuousMap.id Circle).Homotopic (row q) ∧
    ∃ v : C(Circle,Circle), (ContinuousMap.id Circle).Homotopic v ∧
      ∀ w, j ((1,q (w,1)),v w) = ringAt e a (1,w)

abbrev Extend_Stmt : Prop :=
  ∀ {k e r}, RudolphSplice5Ring.Ring k e r → Lamp k e →
    ∀ {T R}, Tube T R → Bright k T →
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ j q, RightBridge T R e a j q

abbrev Carry_Stmt : Prop :=
  ∀ {m : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (l : Fin m → C(Circle,P)) (r : C(Circle,P)), Ordered l r → ∀ (f : C(P,Q))
    (r' : C(Circle,Q)), (f.comp r).Homotopic r' → Ordered (fun k => f.comp (l k)) r'

abbrev Relocate_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {P : Type} [TopologicalSpace P] {e a}
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)},
    Parts W e a P i j → Roots W i j l → ∀ h : ↥(RudolphDiskExterior.outer e a) ≃ₜ ↥(RudolphDiskExterior.outer e a),
    ∃ i' j', Parts W e a P i' j' ∧ Roots W i' j' l ∧
      ∀ x : ↥(RudolphDiskExterior.outer e a), ∀ p, x.val = j p → (h x).val = j' p

end Frontier.RudolphForest8
end
