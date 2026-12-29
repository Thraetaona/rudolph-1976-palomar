module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs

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

def Bright (k : Loop) (T : Chart) :=
  ∃ h : Local, Frame k h ∧ (∀ z : Circle, h (z,0) = k z) ∧
    0 < (fderiv ℝ (⇑h) ((1:ℂ),0)).det ∧
    0 < fderiv ℝ (radiusSq ∘ ⇑h) ((1:ℂ),0) ((1:ℂ),0) ∧
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ z : Circle, ∀ y : ℂ, ‖y‖ ≤ c → T (z,y) = h (z,y)

def Ordered {m : ℕ} {P : Type} [TopologicalSpace P]
    (l : Fin m → C(Circle,P)) (r : C(Circle,P)) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (f : C(P,Y)) {y : Y} (a : ∀ z, Path y z),
    ∃ u : Fin m → Travel y, (∀ k, Free (valueAt a (f.comp (l k))) (u k)) ∧
      valueAt a (f.comp r) = (List.ofFn u).sum

def Roots {m : ℕ} {P : Type} [TopologicalSpace P] (W : Fin m → Chart)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) (l : Fin m → C(Circle,P)) : Prop :=
  ∀ k z w, ∃ x : Piece W k, x.val = face (W k) z w ∧ i ⟨k,x⟩ = j (l k z,w)

def Tree {m : ℕ} (W : Fin m → Chart) (T : Chart) (R : ℝ) :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) (l : Fin m → C(Circle,P)) (r : C(Circle,P)),
    Built W T R P i j ∧ Roots W i j l ∧ (∀ z w, j (r z,w) = ray T (z,w) R) ∧ Ordered l r

def Grove {m : ℕ} (W : Fin m → Chart) (k : Loop) :=
  ∃ T R, Tube T R ∧ Bright k T ∧ Tree W T R

def Mobility : Prop :=
  ∀ {k l : Loop} {T R}, Isotopic k l → Tube T R → Bright k T →
    ∃ f : E → E, ContinuousOn f (outside T R) ∧ InjOn f (outside T R) ∧
      outside (f ∘ T) R = f '' outside T R ∧ Tube (f ∘ T) R ∧ Bright l (f ∘ T)

abbrev Move_Stmt : Prop :=
  Mobility → ∀ {m : ℕ} (W : Fin m → Chart) {k l}, Isotopic k l → Grove W k → Grove W l

abbrev One_Stmt : Prop :=
  ∀ (W : Fin 1 → Chart) {k}, Tube (W 0) (1/4) → Bright k (W 0) → Grove W k

end Frontier.RudolphForest8
end
