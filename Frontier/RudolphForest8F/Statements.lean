module

public import Frontier.RudolphForest8E.Proofs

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

open Frontier.RudolphDiskExterior Frontier.RudolphCapPage

def Tracked {m : ℕ} {P : Type} [TopologicalSpace P] (W : Fin m → Chart)
    (e : Local) (a : ℝ) (i : C(PiecesOf W,E)) (j : C(P × Circle,E))
    (l : Fin m → C(Circle,P)) (r : C(Circle,P)) :=
  Parts W e a P i j ∧ Roots W i j l ∧ Ordered l r ∧
    ∃ v : C(Torus,Circle), (ContinuousMap.id Circle).Homotopic (row v) ∧
      ∀ z w, j (r z,v (z,w)) = ringAt e a (z,w)

abbrev Shear_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R →
    ∀ {a}, 0 < a → a < R → ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Parts W e a P i j → Roots W i j l → Ordered l r →
    ∀ {q}, Along e a j r q → Fiberwise q → Untwisted q →
    (ContinuousMap.id Circle).Homotopic (row q) → ∀ v : C(Circle,Circle),
    (ContinuousMap.id Circle).Homotopic v →
    (∀ w, j (r (q (w,1)),v w) = ringAt e a (1,w)) →
    ∃ i' j', Tracked W e a i' j' l r

abbrev Mark_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R →
    ∀ {a}, 0 < a → a < R → ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Tracked W e a i j l r → ∀ {s : ℝ}, s^2 = 1 →
      ∃ β, Turn s β ∧ Tree W (twist (fun x => e (x.1,x.2)) β) a

abbrev Corridor_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R → Lamp k e →
    Grove W k → ∀ {s : ℝ}, s^2 = 1 → ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a < R ∧ ∃ β, Turn s β ∧ Tree W (twist (fun x => e (x.1,x.2)) β) a

end Frontier.RudolphForest8
end
