module

public import Frontier.RudolphAffine9.Proofs
public import Frontier.RudolphConnector9P.Proofs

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
namespace Frontier.RudolphPlaced9

open Frontier.RudolphFilled Frontier.RudolphDiskExterior Frontier.RudolphCapPage
  Frontier.RudolphDisk8

open Frontier.RudolphConnector9 (CoreD Hull closed unit origin Domain outsideChart
  horizontal vertical interpolate)
open Frontier.RudolphAffine9 (Planar Linked9)
open scoped OnePoint


def Translate (h : ℂ ≃ₜ ℂ) (x y : ℂ) :=
  ∀ᶠ t in 𝓝 (0:ℂ), h (x+t) = y+t

abbrev Place_Stmt : Prop :=
  ∀ {m : ℕ} {x y : Fin m → ℂ}, Function.Injective x → Function.Injective y →
    ∃ h : ℂ ≃ₜ ℂ, ∀ j, Translate h (x j) (y j)

def Globe {Y : Type} [TopologicalSpace Y] {m : ℕ} (S : Set Y)
    (l : Fin m → C(Circle,Y)) : Prop :=
  ∀ y : Fin m → ℂ, Function.Injective y →
    ∃ (A : C(↥S,OnePoint ℂ)) (D : Fin m → C(↥disk2,OnePoint ℂ)),
      Function.Bijective (Sum.elim (⇑A) (fun p : Fin m × CoreD => D p.1 (closed p.2))) ∧
      (∀ j z, ∃ x : ↥S, x.val = l j z ∧ A x = D j (unit z)) ∧
      (∀ j, D j origin = ↑(y j)) ∧
      ∀ j, ∃ b : ℂ, b ≠ 0 ∧
        ∀ᶠ z in 𝓝 (⟨0,by simp⟩ : CoreD), D j (closed z) = ↑(y j + b*z.val)

abbrev Sphere_Stmt : Prop :=
  ∀ {P Y : Type} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Y] [T2Space Y]
    {m : ℕ} {l : Fin m → C(Circle,P)} {r : C(Circle,P)}, Planar l r →
    ∀ {b : Bool} (i : C(P,Y)) (g : C(↥disk2,Y)), Function.Injective i → Function.Injective g →
    (∀ z, i (r (RudolphCapPage.orient b z)) = g (unit z)) →
    (∀ x z, i x = g z → z.val ∈ circle1) →
    Globe (range i ∪ range g) (fun j => i.comp (l j))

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

end Frontier.RudolphPlaced9
end
