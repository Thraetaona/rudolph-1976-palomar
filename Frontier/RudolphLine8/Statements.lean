module

public import Frontier.RudolphCord8.Proofs
public import Frontier.RudolphForest8A.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphLine8


open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology


open Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine


variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}

open Frontier.RudolphSurface7RSites
def Anchor (G : Diagram K idx pos) (ρ : ℝ) (D : Book X)
    (l : Fin m → Circle → E) (f : X → E) (γ : Places G ρ X) :=
  ∀ k (x : Model (G.rep (idx k)).a ρ (G.rep (idx k)).ts) z w,
    x.val = face (model (G.rep (idx k)).a ρ (G.rep (idx k)).ts) z w →
    D.phase (γ k x) = 1 → f (γ k x) = l k (longitude (pos k) z)

def Anchored (G : Diagram K idx pos) (ρ : ℝ) (D : Book X) (l : Fin m → Circle → E) (f : X → E) : Prop :=
  ∃ γ : Places G ρ X, (∀ k, Origin D (γ k)) ∧
  Anchor G ρ D l f γ ∧
  ∃ tag : X → Option (Fin m × Row),
    (∀ x, ¬ Turns D G.S x → ∃ i, tag x = some (G.label.number i).val) ∧
    ∀ i : Fin G.N,
      ∃ b C e, Pattern (G.D.p i) (G.D.q i) b C ∧ Site C D (G.D.copies i) e ∧
        Clear e ∅ ∧ Coordinates (γ (G.label.number i).val.1) (G.D.copies i) (G.D.p i) (G.D.q i) e ∧ (∀ y, tag (e y) = some (G.label.number i).val) ∧
        oriented (G.D.positive (G.D.root i)) b = turns (G.D.incoming i) ∧
        ∀ x, ¬ Turns D G.S x → tag x = some (G.label.number i).val → x ∈ range e

abbrev Line_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {ρ : ℝ} {W : Fin m → Chart} {A : ∀ k, Book (Piece W k)},
    (∀ k, Ready (W k) (1/4)) → (∀ k, RudolphCord8.Attached (pos k) (G.rep (idx k)).a ρ (G.rep (idx k)).ts (A k)) →
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ {side : Bool} {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {Q : Book ↥(outer e a)}, Fits i j A Q →
    ∀ {D : Book ↥(full d e a)}, Capping Q D →
    ∀ P : Quot (bindRim e a Q.phase) ≃ₜ ↥(page D.phase),
    (∀ (z : ↥(page Q.phase)) (t : ℝ),
      (D.flow.go (t,(P (Quot.mk _ (.inl z))).val)).val.val = (Q.flow.go (t,z.val)).val) →
    (∀ z : ↥disk2, D.flow.go (1,(P (Quot.mk _ (.inr z))).val) = (P (Quot.mk _ (.inr z))).val) →
    ∀ {l}, RudolphForest8.Roots W i j l →
    Anchored G ρ D (fun k z => j (l k z,1)) (fun y => y.val.val)


abbrev Forget_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {ρ D l f}, Anchored G ρ (D : Book X) l f → Lined G ρ D

end Frontier.RudolphLine8
end
