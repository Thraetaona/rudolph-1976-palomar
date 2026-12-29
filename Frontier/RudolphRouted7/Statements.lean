module

public import Frontier.RudolphDiameter7.Proofs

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
namespace Frontier.RudolphRouted7

def ring {S : Set E} (J : C(↥S × Circle,E)) (w : Circle) := range (fun q => J (q,w))

def ConnectedRims {S : Set E} (J : C(↥S × Circle,E))
    (T U : Chart) (r : ℝ) (F G : E → E) : Prop :=
  ∀ w, ∃ l m n : C(Circle,↥(ring J w)),
    (∀ z, (l z).val = F (ray T (z,w) r)) ∧
    (∀ z, (m z).val = G (ray U (z,w) r)) ∧
    (∀ z, (n z).val = ray (joint T U) (z,w) r) ∧ ProductLaw l m n

def Branch {p q : ℕ} (W : Fin (p+q) → Chart) (x y z : Loop) : Prop :=
  ∃ (r : ℝ) (T U : Chart), 0 < r ∧ r < 1/2 ∧
    Centered x T ∧ Centered y U ∧ Centered z (joint T U) ∧
    Tube T r ∧ Tube U r ∧ Tube (joint T U) r ∧
    RudolphSplice5Sides.Signed (W ∘ Fin.castAdd q) T r ∧
    RudolphSplice5Sides.Signed (W ∘ Fin.natAdd p) U r ∧
    ∃ (F G : E → E) (S : Set E) (_ : CompactSpace ↥S)
      (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)),
      Placement T U (joint T U) r r r F G (middle (1/4/2) (1-r^2)) ∧
      Built W (joint T U) r ↥S i j ∧ ConnectedRims j T U r F G

abbrev Fit_Stmt : Prop :=
  ∀ {T U : Chart} {r : ℝ}, Tube T r → Tube U r → r < 1/2 →
    Window 1 (1/4) r T → Window (-1) (1/4) r U →
    ∃ F G, RimStep 1 (1/4) (1/4/2) r T F ∧ RimStep (-1) (1/4) (1/4/2) r U G ∧
      Placement T U (joint T U) r r r F G (middle (1/4/2) (1-r^2))

abbrev Pair_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {x y z}, (∀ j, Reversible (W j)) →
    Splice x y z → Refit (W ∘ Fin.castAdd q) 1 x → Refit (W ∘ Fin.natAdd p) (-1) y →
    Branch (p := p) (q := q) W x y z

def Routed {m : ℕ} (W : Fin m → Chart) : Prop :=
  ∀ (p q : ℕ) (j : Fin (p+q) → Fin m) (a b c : Loop),
    Splice a b c → SumBook (W ∘ j ∘ Fin.castAdd q) a → SumBook (W ∘ j ∘ Fin.natAdd p) b →
    ∃ x y z, Isotopic a x ∧ Isotopic b y ∧ Isotopic c z ∧ Splice x y z ∧
      Branch (p := p) (q := q) (W ∘ j) x y z

abbrev Actual_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ W A, Sources G ρ W A → Routed W

end Frontier.RudolphRouted7
end
