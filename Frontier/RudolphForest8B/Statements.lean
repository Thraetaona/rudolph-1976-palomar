module

public import Frontier.RudolphForest8A.Proofs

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

def Fitted {m : ℕ} (W : Fin m → Chart) (s : ℝ) (x : Loop) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T, Tube T r ∧ Window s (1/4) r T ∧ Centered x T ∧ Tree W T r

abbrev Merge_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {x y z}, Splice x y z →
    Fitted (W ∘ Fin.castAdd q) 1 x → Fitted (W ∘ Fin.natAdd p) (-1) y →
    ∃ T r, Tube T r ∧ Centered z T ∧ Tree W T r

abbrev Shift_Stmt : Prop :=
  ∀ {m : ℕ} {Q : Type} [AddGroup Q] (l : Fin m → Q) (v : Q),
    Free (List.ofFn l).sum v →
      ∃ r : Fin m → Q, (∀ k, Free (l k) (r k)) ∧ v = (List.ofFn r).sum

abbrev Index_Stmt : Prop :=
  ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace Q]
    {i : C(P × Circle,E)} {j : C(Q × Circle,E)}, Function.Injective j →
    (∀ x, Carries j (fun w => i (x,w))) → ∃ f : C(P,Q), ∀ x w, j (f x,w) = i (x,w)

abbrev Combine_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {X Y : Set E} {P Q : Type}
    [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [CompactSpace Q]
    {i : C(PiecesOf (W ∘ Fin.castAdd q),E)} {j : C(P × Circle,E)}
    {f : C(PiecesOf (W ∘ Fin.natAdd p),E)} {g : C(Q × Circle,E)},
    Deck (W ∘ Fin.castAdd q) X i j → Deck (W ∘ Fin.natAdd p) Y f g → Disjoint X Y →
    ∃ (S : Set E) (_ : CompactSpace ↥S) (ii : C(PiecesOf W,E)) (J : C(↥S × Circle,E)),
      Deck W (X ∪ Y) ii J ∧ (∀ u, Carries j u ∨ Carries g u → Carries J u) ∧
        (∀ k x, ii ⟨Fin.castAdd q k,x⟩ = i ⟨k,x⟩) ∧
        (∀ k x, ii ⟨Fin.natAdd p k,x⟩ = f ⟨k,x⟩)

end Frontier.RudolphForest8
end
