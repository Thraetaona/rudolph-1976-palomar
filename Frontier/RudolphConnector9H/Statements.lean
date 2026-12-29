module

public import Frontier.RudolphConnector9G.Proofs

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

abbrev Merge_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {x y z}, Splice x y z →
    Fitted9 (W ∘ Fin.castAdd q) 1 x → Fitted9 (W ∘ Fin.natAdd p) (-1) y →
    ∃ T r, Tube T r ∧ Centered z T ∧ Tree9 W T r

abbrev Mark_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R →
    ∀ {a}, 0 < a → a < R → ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Tracked W e a i j l r → Planar l r → ∀ {s : ℝ}, s^2 = 1 →
      ∃ β, Turn s β ∧ Tree9 W (twist (fun x => e (x.1,x.2)) β) a

abbrev Corridor_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R → Lamp k e →
    Grove9 W k → ∀ {s : ℝ}, s^2 = 1 → ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a < R ∧ ∃ β, Turn s β ∧ Tree9 W (twist (fun x => e (x.1,x.2)) β) a

abbrev Refit_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {s k}, s^2 = 1 → FreeSide s k →
    Grove9 W k → Fitted9 W s k

abbrev Pair_Stmt : Prop :=
  Mobility → ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {x y z}, Splice x y z →
    Grove9 (W ∘ Fin.castAdd q) x → Grove9 (W ∘ Fin.natAdd p) y → Grove9 W z

abbrev Assemble_Stmt : Prop :=
  Mobility → ∀ {m : ℕ} {W : Fin m → Chart} {Y : Fin m → Loop},
    (∀ j, Tube (W j) (1/4) ∧ Bright (Y j) (W j)) →
    ∀ k, HasSum (List.ofFn Y) k → Grove9 W k

end Frontier.RudolphConnector9
end
