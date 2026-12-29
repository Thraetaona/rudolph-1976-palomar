module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs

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

/-- Fill every incoming circle with the open disk, retaining the actual
connector points on the rims. No topology is imposed on this disjoint sum. -/
abbrev CoreD := {z : ℂ // ‖z‖ < 1}
abbrev Hull (P : Type) (m : ℕ) := P ⊕ (Fin m × CoreD)

def closed (z : CoreD) : ↥disk2 := ⟨z.val,z.property.le⟩
def unit (z : Circle) : ↥disk2 := ⟨z,(Circle.norm_coe z).le⟩

/-- A unique coordinate on the entire filled space. Continuity on
closed pieces includes agreement on every parametrized input circle. -/
structure Picture {P : Type} [TopologicalSpace P] {m : ℕ}
    (l : Fin m → C(Circle,P)) (r : C(Circle,P)) (f : Hull P m → ℂ) : Prop where
  inj : Function.Injective f
  mem : ∀ x, ‖f x‖ ≤ 1
  onto : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ x, f x = z
  cont : Continuous (fun x : P => f (.inl x))
  edge : ∀ z : Circle, f (.inl (r z)) = z
  fill : ∀ j, ∃ v : C(↥disk2,ℂ), (∀ z : CoreD, v (closed z) = f (.inr (j,z))) ∧
    ∀ z : Circle, v (unit z) = f (.inl (l j z))

def Planar {P : Type} [TopologicalSpace P] {m : ℕ}
    (l : Fin m → C(Circle,P)) (r : C(Circle,P)) := ∃ f, Picture l r f

def Tree9 {m : ℕ} (W : Fin m → Chart) (T : Chart) (R : ℝ) :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) (l : Fin m → C(Circle,P)) (r : C(Circle,P)),
    Built W T R P i j ∧ Roots W i j l ∧ (∀ z w, j (r z,w) = ray T (z,w) R) ∧
    Ordered l r ∧ Planar l r

def Grove9 {m : ℕ} (W : Fin m → Chart) (k : Loop) :=
  ∃ T R, Tube T R ∧ Bright k T ∧ Tree9 W T R

def Fitted9 {m : ℕ} (W : Fin m → Chart) (s : ℝ) (x : Loop) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T, Tube T r ∧ Window s (1/4) r T ∧ Centered x T ∧ Tree9 W T r

abbrev Move_Stmt : Prop :=
  Mobility → ∀ {m : ℕ} (W : Fin m → Chart) {k l}, Isotopic k l → Grove9 W k → Grove9 W l

abbrev One_Stmt : Prop :=
  ∀ (W : Fin 1 → Chart) {k}, Tube (W 0) (1/4) → Bright k (W 0) → Grove9 W k

abbrev Nil_Stmt : Prop := ∀ W : Fin 0 → Chart, Grove9 W standard

abbrev Radial_Stmt : Prop :=
  ∀ {R : ℝ}, 0 < R → ∀ z : ℂ,
    (normSq (R • z) ≤ R^2 ↔ ‖z‖ ≤ 1) ∧
    (normSq (R • z) = R^2 ↔ ‖z‖ = 1)

end Frontier.RudolphConnector9
end
