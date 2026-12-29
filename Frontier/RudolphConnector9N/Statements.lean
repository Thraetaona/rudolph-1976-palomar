module

public import Frontier.RudolphConnector9M.Proofs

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


open Frontier.RudolphCapPage
open scoped OnePoint

def origin : ↥disk2 := ⟨0,by simp [disk2]⟩

/-- A spherical coordinate with the given boundary parametrizations and
arbitrary distinct finite target positions of every filled center. -/
def Globe {Y : Type} [TopologicalSpace Y] {m : ℕ} (S : Set Y)
    (l : Fin m → C(Circle,Y)) : Prop :=
  ∀ y : Fin m → ℂ, Function.Injective y →
    ∃ (A : C(↥S,OnePoint ℂ)) (D : Fin m → C(↥disk2,OnePoint ℂ)),
      Function.Bijective (Sum.elim (⇑A) (fun p : Fin m × CoreD => D p.1 (closed p.2))) ∧
      (∀ j z, ∃ x : ↥S, x.val = l j z ∧ A x = D j (unit z)) ∧
      (∀ j, D j origin = ↑(y j))

abbrev Sphere_Stmt : Prop :=
  ∀ {P Y : Type} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Y] [T2Space Y]
    {m : ℕ} {l : Fin m → C(Circle,P)} {r : C(Circle,P)}, Planar l r →
    ∀ {b : Bool} (i : C(P,Y)) (g : C(↥disk2,Y)), Function.Injective i → Function.Injective g →
    (∀ z, i (r (RudolphCapPage.orient b z)) = g (unit z)) →
    (∀ x z, i x = g z → z.val ∈ circle1) →
    Globe (range i ∪ range g) (fun j => i.comp (l j))

abbrev Remap_Stmt : Prop :=
  ∀ {S : Type} [TopologicalSpace S] {m : ℕ}
    (A : C(S,OnePoint ℂ)) (D : Fin m → C(↥disk2,OnePoint ℂ)),
    Function.Bijective (Sum.elim (⇑A) (fun p : Fin m × CoreD => D p.1 (closed p.2))) →
    (∀ j, D j origin ≠ (OnePoint.infty : OnePoint ℂ)) →
    ∀ y : Fin m → ℂ, Function.Injective y →
    ∃ h : OnePoint ℂ ≃ₜ OnePoint ℂ, h (OnePoint.infty : OnePoint ℂ) = (OnePoint.infty : OnePoint ℂ) ∧ (∀ j, h (D j origin) = ↑(y j))

end Frontier.RudolphConnector9
end
