module

public import Frontier.RudolphConnector9N.Proofs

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

open Frontier.RudolphFilled Frontier.RudolphDiskExterior Frontier.RudolphCapPage
  Frontier.RudolphDisk8

def Domain {P Y : Type} [TopologicalSpace P]
    (j : C(P × Circle,E)) (e : Local) (a : ℝ) (u : Y → E) : Set Y :=
  {y | (∃ x, u y = j (x,1)) ∨ ∃ z : ↥disk2, u y = e (z.val,(a:ℂ))}

abbrev Pin_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : Local} {a ρ : ℝ}
    {s : Bool} {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}
    {A : ∀ k, Book (Piece W k)} {Q : Book ↥(outer e a)} {B : Book ↥(full d e a)},
    RudolphTube.Tube d e ρ → 0 < a → a < ρ →
    Layout W e a s P i j → Fits i j A Q → Linked9 W e a s i j →
    ∀ H : Quot (bindRim e a Q.phase) ≃ₜ ↥(page B.phase),
    (∀ (z : ↥(page Q.phase)) (t : ℝ),
      (B.flow.go (t,(H (Quot.mk _ (.inl z))).val)).val.val = (Q.flow.go (t,z.val)).val) →
    (∀ (z : ↥disk2) (t : ℝ),
      (B.flow.go (t,(H (Quot.mk _ (.inr z))).val)).val.val =
        e (z.val,(a:ℂ) * (RudolphCapPage.orient s (cis t) : ℂ))) →
    ∀ {Y : Type} [TopologicalSpace Y] (J : Y ≃ₜ ↥(page B.phase)),
    ∃ (l : Fin m → C(Circle,P)) (f : C(P,Y)),
      Roots W i j l ∧ (∀ z, (J (f z)).val.val.val = j (z,1)) ∧
      Pinned (fun k => f.comp (l k)) ∧
      Globe (Domain j e a (fun y => (J y).val.val.val)) (fun k => f.comp (l k))

end Frontier.RudolphConnector9
end
