module

public import Frontier.RudolphConnector9A.Proofs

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

def south (U : C(Ann,ℂ)) := ∀ z, U (0,z) = (1/2 : ℝ) • (z:ℂ)

abbrev Band_Stmt : Prop :=
  ∃ U : C(Ann,ℂ), Function.Injective U ∧ south U ∧ (∀ z : Circle, U (1,z) = z) ∧
    (∀ x, ‖U x‖ = (1+(x.1:ℝ))/2) ∧ (∀ v : ℂ, 1/2 ≤ ‖v‖ → ‖v‖ ≤ 1 → ∃ x, U x = v)

abbrev Collar_Stmt : Prop :=
  ∀ {m : ℕ} {P S : Type} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace S] [T2Space S] {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Planar l r → ∀ (i : C(P,S)) (j : C(Ann,S)),
    Function.Injective i → Function.Injective j →
    (∀ x, (∃ y, x = i y) ∨ ∃ z, x = j z) →
    (∀ x t z, i x = j (t,z) ↔ t = 0 ∧ x = r z) →
    Planar (fun k => i.comp (l k)) ⟨fun z => j (1,z),by fun_prop⟩

abbrev Fusion_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {T R} {e a} {P S : Type}
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace S] [T2Space S]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Built W T R P i j → (∀ z w, j (r z,w) = ray T (z,w) R) → Planar l r →
    ∀ {j' q}, Bridge T R e a j' q → ∀ {F : C(S × Circle,E)}, Function.Injective F →
    ∀ {f : C(P,S)} {g : C(Ann,S)},
      (∀ x w, F (f x,w) = j (x,w)) → (∀ x w, F (g x,w) = j' (x,w)) →
      (∀ x, (∃ y, ∀ w, F (x,w) = j (y,w)) ∨ ∃ y, ∀ w, F (x,w) = j' (y,w)) →
      Planar (fun k => f.comp (l k)) ⟨fun z => g (1,z),by fun_prop⟩

end Frontier.RudolphConnector9
end
