module

public import Frontier.RudolphRelay10.Proofs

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
namespace Frontier.RudolphStage10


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


def Assigned (G : Diagram K idx pos) (k : Fin m) (t : Stage) (l : Fin G.N) :=
  (G.label.number l).val = (k,row t)

def Mounted (G : Diagram K idx pos) (ρ : ℝ)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ i, Cut G.D i R) (γ : Places G ρ ↥A) (k : Fin m) (xs : List Stage)
    (t : Stage) (l : Fin G.N) :=
  let M := G.rep (idx k)
  let T := shellAt M.a ρ xs t
  let σ := pos k
  let L := (V l).family.slots
  Assigned G k t l ∧ G.D.copies l = t.after ∧ G.D.p l = t.p ∧ G.D.q l = t.q ∧
  G.D.positive (G.D.root l) = σ ∧ ExactChart (V l) (γ k) T ∧
  (∀ c z r, ∃ w, w.val = T (location t.p t.q σ (L.label c) z r) ∧
    (J ((V l).circles (c,z,r))).val = γ k w) ∧
  ∀ y : Point, 1/4 ≤ ‖value t.p t.q y‖ → ‖value t.p t.q y‖ ≤ 1/2 →
    ∀ w, w.val = T y → D.phase (γ k w) = 1 →
      ∃! u : Rings (G.D.copies l), location t.p t.q σ (L.label u.1) u.2.1 u.2.2 = y ∧
        u.2.2.val = ‖value t.p t.q y‖ ∧ L.label u.1 = direction (value t.p t.q y) ∧
        (J ((V l).circles u)).val = γ k w

def Across (G : Diagram K idx pos) (ρ : ℝ)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ i, Cut G.D i R) (γ : Places G ρ ↥A) (k : Fin m)
    (C : Book (Model (G.rep (idx k)).a ρ (G.rep (idx k)).ts)) :=
  let M := G.rep (idx k)
  ∀ xs t ys, M.ts = xs ++ t::ys →
    let s := step M.a ρ 0 1 xs t
    let T := shellAt M.a ρ xs t
    ∃! l, Mounted G ρ J V γ k xs t l ∧
      ∀ y ∈ layer (extent s) t.p t.q, ∃ w, w.val = T y ∧
        C.phase w = (V l).family.c * direction (value t.p t.q y) ^ t.after ∧
        (1/2 ≤ ‖value t.p t.q y‖ →
          ∀ v, (C.flow.go (v,w)).val = T (spin t.p t.q (v/t.after) y))

abbrev Mount_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    AtCuts G ρ J V γ → ∀ k xs t ys, (G.rep (idx k)).ts = xs ++ t::ys →
    ∃! l, Mounted G ρ J V γ k xs t l

abbrev Across_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    AtCuts G ρ J V γ → ∀ k, let M := G.rep (idx k)
      ∀ {C : Book (Model M.a ρ M.ts)}, Complete M.m M.a ρ M.ts C →
        (∀ w, D.phase (γ k w) = C.phase w) → Across G ρ J V γ k C

abbrev Trim_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    AtCuts G ρ J V γ → ∀ y, y ∈ trim V ↔
      ∀ k xs t ys, (G.rep (idx k)).ts = xs ++ t :: ys →
      ∀ (u : Point) w, w.val = shellAt (G.rep (idx k)).a ρ xs t u → (J y).val = γ k w →
        ‖value t.p t.q u‖ ≤ 1/4 ∨ 1/2 ≤ ‖value t.p t.q u‖

end Frontier.RudolphStage10
end
