module

public import Frontier.RudolphCaps5Select.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Open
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

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band

open Frontier.RudolphCaps5Sweep

open Frontier.RudolphCaps5Confine Frontier.RudolphCaps5Trim

open Frontier.RudolphCaps5Select

def Into {Y : Type} [TopologicalSpace Y] (A U : Set Y) :=
  ∃ f : C(↥U,Y), Set.range f ⊆ A ∧
    ContinuousMap.Homotopic (⟨Subtype.val,continuous_subtype_val⟩ : C(↥U,Y)) f

def Two {Y : Type} [TopologicalSpace Y] (A : Set Y) :=
  ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧ Into A U ∧ Into A V

def remainder {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] (e : C(B × Radial,Y)) :=
  {x | ¬ ∃ b r, r ≠ RudolphBookCyclic.inner ∧ r ≠ outerRim ∧ e (b,r) = x}

abbrev Split_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace B] [CompactSpace B]
    (e : C(B × Radial,Y)), Function.Injective e →
    IsClosed (remainder e) → Two (remainder e)

abbrev Cover_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R},
    Stable G J V → Two (trim V)

end
end Frontier.RudolphCaps5Open
