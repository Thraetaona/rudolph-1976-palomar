module

public import Frontier.RudolphAmbient10.Proofs
public import Frontier.RudolphFrame10.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphPartition10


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



open Frontier.RudolphStage10 Frontier.RudolphWalls10
  Frontier.RudolphPattern10A Frontier.RudolphPattern10B Frontier.RudolphPattern10C
open Frontier.RudolphCaps5Glue (Disc edge Core includeCore)


open Frontier.RudolphFrame10

def InSheet (G : Diagram K idx pos) (ρ : ℝ)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut G.D i R) (γ : Places G ρ ↥A)
    (l : Fin G.N) (c : Fin (G.D.copies l)) (x : Slice Z A h) :=
  ∃ (k : Fin m) (xs : List Stage) (t : Stage) (ys : List Stage),
    (G.rep (idx k)).ts = xs ++ t::ys ∧ Assigned G k t l ∧
    (let M := G.rep (idx k)
     let s := step M.a ρ 0 1 xs t
     let u := (V l).family.slots.label c
     (∃ y ∈ sheet (extent s) t.p t.q u, Reaches (G := G) (ρ := ρ) J γ k (shellAt M.a ρ xs t y) x) ∨
       (xs = [] ∧ ∃ (b : Roots t.p u) (z : Core),
         Reaches (G := G) (ρ := ρ) J γ k (start (pos k) (direction s*b.val) (includeCore z)) x))

def atIndex (G : Diagram K idx pos) (ρ : ℝ)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut G.D i R) (γ : Places G ρ ↥A)
    (S : Set (Slice Z A h)) (i : Option (Σ l, Fin (G.D.copies l))) (y : Slice Z A h) :=
  match i with
  | none => y ∈ S
  | some b => InSheet G ρ J V γ b.1 b.2 y

abbrev Index_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    ∀ k xs t ys, (G.rep (idx k)).ts = xs ++ t::ys → ∀ l, Assigned G k t l →
    ∀ c x, InSheet G ρ J V γ l c x ↔
    (let M := G.rep (idx k)
     let s := step M.a ρ 0 1 xs t
     let u := (V l).family.slots.label c
     (∃ y ∈ sheet (extent s) t.p t.q u, Reaches (G := G) (ρ := ρ) J γ k (shellAt M.a ρ xs t y) x) ∨
       (xs = [] ∧ ∃ (b : Roots t.p u) (z : Core),
         Reaches (G := G) (ρ := ρ) J γ k (start (pos k) (direction s*b.val) (includeCore z)) x))

abbrev Partition_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A}
    {S : Set (Slice Z A h)},
    Prepared G ρ J V γ → (∀ y, (J y).val.val = Z.proj y.val) →
    RudolphAmbient10.Split G ρ γ (fun y => (J y).val) S →
      ∀ y ∈ trim V, ∃! i, atIndex G ρ J V γ S i y

end Frontier.RudolphPartition10
end
