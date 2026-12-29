module

public import Frontier.RudolphCaps5Cuts.Proofs
public import Frontier.RudolphHandles5Place.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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

namespace Frontier.RudolphJoin5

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
open Frontier.RudolphHandles5Cover Frontier.RudolphTrace
open Frontier.RudolphHandles5Layer

open Frontier.RudolphHandles5Place Frontier.RudolphBookCyclic

abbrev Join_Stmt : Prop :=
  ∀ {u m : ℕ} {K : Fin u → Loop} {idx : Fin m → Fin u} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ (R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x) (V : ∀ i, Cut G.D i R),
      RudolphCaps5Cuts.Placed G J V →
      ∃ (B : Family G.D (forward R)) (r : Fin G.N → C(Circle,Slice Z A h)),
      (∀ i, Located (D := D) (B i) ∧ Companion (D := D) (B i) (r i) ∧
        Function.Injective (r i) ∧ Null (r i) ∧ (∃ w, boundary2 w = strip (B i))) ∧
      (∀ i, Local (B i) {y | (J y).val ∈ range (V i).family.place}) ∧
      Placed B ∧ Independent B

end Frontier.RudolphJoin5
end
