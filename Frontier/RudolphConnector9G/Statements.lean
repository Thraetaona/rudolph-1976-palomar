module

public import Frontier.RudolphConnector9E.Proofs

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


abbrev Middle (r : ℝ) := ↥(Strip (1/4/2) (1-r^2))

abbrev Fork_Stmt : Prop :=
  ∀ {P Q S : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace S]
    [CompactSpace P] [CompactSpace Q] [T2Space S]
    {p q : ℕ} {l : Fin p → C(Circle,P)} {a : C(Circle,P)}
    {m : Fin q → C(Circle,Q)} {b : C(Circle,Q)}, Planar l a → Planar m b →
    ∀ {r : ℝ} {T U : Chart} {F G c e}, 0 < r → r < 1 →
    Window 1 (1/4) r T → Window (-1) (1/4) r U →
    RimMap 1 (1/4) (1/4/2) r T F c → RimMap (-1) (1/4) (1/4/2) r U G e →
    ∀ {i : C(P,S)} {j : C(Q,S)} {k : C(Middle r,S)} {z : C(Circle,S)} {h : S → E},
    Function.Injective i → Function.Injective j → Function.Injective k → Function.Injective h →
    (∀ x, h (i x) ∈ F '' outside T r) → (∀ y, h (j y) ∈ G '' outside U r) →
    (∀ v, h (i (a v)) = F (ray T (v,1) r)) → (∀ v, h (j (b v)) = G (ray U (v,1) r)) →
    (∀ x, h (k x) = leaf x.val 1) → (∀ v, h (z v) = ray (joint T U) (v,1) r) →
    (∀ x, (∃ y, x = i y) ∨ (∃ y, x = j y) ∨ ∃ y, x = k y) →
    Planar (Fin.append (fun x => i.comp (l x)) (fun x => j.comp (m x))) z

abbrev Exhaust_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {X Y : Set E} {P Q S K : Type}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace S] [TopologicalSpace K]
    {i : C(PiecesOf (W ∘ Fin.castAdd q),E)} {j : C(P × Circle,E)}
    {f : C(PiecesOf (W ∘ Fin.natAdd p),E)} {g : C(Q × Circle,E)}
    {t : C(K × Circle,E)} {incl : C(PiecesOf W,E)} {J : C(S × Circle,E)} {l},
    Deck (W ∘ Fin.castAdd q) X i j → Deck (W ∘ Fin.natAdd p) Y f g →
    Deck W ((X ∪ Y) ∪ range t) incl J → Roots W incl J l →
    ∀ (α : C(P,S)) (β : C(Q,S)) (δ : C(K,S)),
    (∀ k x, incl ⟨Fin.castAdd q k,x⟩ = i ⟨k,x⟩) →
    (∀ k x, incl ⟨Fin.natAdd p k,x⟩ = f ⟨k,x⟩) →
    (∀ x w, J (α x,w) = j (x,w)) → (∀ x w, J (β x,w) = g (x,w)) →
    (∀ x w, J (δ x,w) = t (x,w)) →
    (∀ k z, (∃ x, l k z = α x) ∨ ∃ y, l k z = β y) →
    ∀ x, (∃ y, x = α y) ∨ (∃ y, x = β y) ∨ ∃ y, x = δ y

end Frontier.RudolphConnector9
end
