module

public import Frontier.RudolphConnector9B.Proofs
public import Frontier.RudolphConnector9C.Proofs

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


/-- Preserve the input index when embedding a filled component into a larger one. -/
def place {P Q : Type} {p q : ℕ} (i : P → Q) (u : Fin p → Fin q) :
    Hull P p → Hull Q q :=
  Sum.map i (fun x => (u x.1,x.2))

def draw {P : Type} {p : ℕ} (r : ℝ) (c : ℂ → ℂ) (f : Hull P p → ℂ) (x : Hull P p) :=
  c (Real.sqrt (1-r^2) • f x)

abbrev Region_Stmt : Prop :=
  ∀ {P : Type} [TopologicalSpace P] {p : ℕ} {l : Fin p → C(Circle,P)} {a : C(Circle,P)}
    {f}, Picture l a f → ∀ {s t η r : ℝ} {c}, 0 < r → r < 1 →
    Clips s t η (1-r^2) c →
    Function.Injective (draw r c f) ∧ Continuous (fun x => draw r c f (.inl x)) ∧
    ∀ y : ℂ, (∃ x, draw r c f x = y) ↔ normSq y ≤ 1-r^2 ∧ η ≤ s*y.im

abbrev Overlap_Stmt : Prop :=
  ∀ {P S : Type} [TopologicalSpace P] {p m : ℕ}
    {l : Fin p → C(Circle,P)} {a : C(Circle,P)} {f}, Picture l a f →
    ∀ {s t η r : ℝ} {T : Chart} {F c}, 0 < r → r < 1 → RimMap s t η r T F c →
    ∀ {i : P → S} (u : Fin p → Fin m) {j : S → E}, Function.Injective i → Function.Injective j →
    (∀ x, j (i x) ∈ F '' outside T r) → (∀ z, j (i (a z)) = F (ray T (z,1) r)) →
    ∀ v : ℂ, normSq v ≤ 1-r^2 → s*v.im ≤ η → ∀ y, j y = leaf v 1 →
    ∀ x, place i u x = Sum.inl y ↔ draw r c f x = v

abbrev Paste_Stmt : Prop :=
  ∀ {P Q K S : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace K]
    [TopologicalSpace S] [CompactSpace P] [CompactSpace Q] [CompactSpace K] [T2Space S]
    {p q : ℕ} {i : C(P,S)} {j : C(Q,S)} {k : C(K,S)},
    Function.Injective i → Function.Injective j → Function.Injective k →
    (∀ x y, i x ≠ j y) →
    (∀ x, (∃ y, x = i y) ∨ (∃ y, x = j y) ∨ ∃ y, x = k y) →
    ∀ {a : Hull P p → ℂ} {b : Hull Q q → ℂ} {c : C(K,ℂ)},
    Function.Injective a → Function.Injective b → Function.Injective c →
    Continuous (fun x => a (.inl x)) → Continuous (fun x => b (.inl x)) →
    (∀ x y, a x ≠ b y) →
    (∀ x y, place i (Fin.castAdd q) x = Sum.inl (k y) ↔ a x = c y) →
    (∀ x y, place j (Fin.natAdd p) x = Sum.inl (k y) ↔ b x = c y) →
    ∃ d : Hull S (p+q) → ℂ, Function.Injective d ∧ Continuous (fun x => d (.inl x)) ∧
      (∀ x, d (place i (Fin.castAdd q) x) = a x) ∧
      (∀ x, d (place j (Fin.natAdd p) x) = b x) ∧
      (∀ x, d (.inl (k x)) = c x) ∧
      ∀ z, z ∈ range d ↔ z ∈ range a ∨ z ∈ range b ∨ z ∈ range c

end Frontier.RudolphConnector9
end
