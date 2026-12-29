module

public import Frontier.RudolphRun10.Proofs
public import Frontier.RudolphAmbient10.Proofs
public import Frontier.RudolphTerminal10.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphGlobal10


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

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
open Frontier.RudolphAlign10 Frontier.RudolphWide9 Frontier.RudolphTower9
open Frontier.RudolphStage10 Frontier.RudolphPattern10A Frontier.RudolphPattern10D
  Frontier.RudolphDown9

open Frontier.RudolphPattern10E Frontier.RudolphFrame10 Frontier.RudolphCluster10
open Frontier.RudolphBridge8 (Cover)
open Frontier.RudolphLabels9 (Germ)
open Frontier.RudolphCaps5Glue (disk base glued closes inject)
open Frontier.RudolphPlaced9 (Globe)
open Frontier.RudolphAction9 (Acts)
abbrev Map_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A}
    {S : Set (Slice Z A h)} {r : Fin m → C(Circle,Slice Z A h)},
    0 < m → IsClosed S → IsCompact (trim V) → Globe S r →
    (∀ k c, seam (V (G.label.root k).val) RudolphBookCyclic.inner c = r k) →
    (∀ z : ℤ, ∀ y ∈ S, R.act z y = y) →
    Prepared G ρ J V γ → (∀ y, (J y).val.val = Z.proj y.val) →
    RudolphAmbient10.Split G ρ γ (fun y => (J y).val) S →
    ∀ (δ : Slot G.D → C(Circle,↥(trim V))) (u : RudolphCaps5Glue.Space δ ≃ₜ RudolphCaps5Glue.Space δ)
      (time : ℤ), Boundary G V δ → Acts δ (R.act time) u →
      ∃ F : C(RudolphCaps5Glue.Space δ,OnePoint ℂ), Cover F u ∧
        ∀ b, ∃ c, Germ F c (disk δ b)

end Frontier.RudolphGlobal10
end
