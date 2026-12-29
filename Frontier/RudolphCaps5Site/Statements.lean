module

public import Frontier.RudolphCaps5Actual.Proofs
public import Frontier.RudolphHandles5Cover.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Site
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section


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
open scoped unitInterval Classical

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

variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}

/-- Retain both disjoint occurrence labels and the prescribed velocity at
the inner end of every interpolation band. -/
def Timed (G : Diagram K idx pos) (D : Book X) : Prop :=
  ∃ tag : X → Option (Fin m × Row), ∀ i : Fin G.N,
    ∃ b C e, Pattern (G.D.p i) (G.D.q i) b C ∧ Site C D (G.D.copies i) e ∧
      Clear e ∅ ∧ (∀ y, tag (e y) = some (G.label.number i).val) ∧
      oriented (G.D.positive (G.D.root i)) b = turns (G.D.incoming i)

abbrev Timed_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {W : Fin m → Chart} {A : ∀ k, Book (Piece W k)},
    (∀ k, Ready (W k) (1/4)) → (∀ k, Rooted (A k) (G.rep (idx k)).ts 0) →
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ {side : Bool} {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {Q : Book ↥(outer e a)}, Fits i j A Q →
    ∀ {D : Book ↥(full d e a)}, Capping Q D → Timed G D

abbrev Read_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {D : Book X}, Timed G D → Framed G D

end
end Frontier.RudolphCaps5Site
