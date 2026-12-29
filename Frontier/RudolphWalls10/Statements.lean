module

public import Frontier.RudolphStage10.Proofs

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
namespace Frontier.RudolphWalls10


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



def closedTube (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) : Set E :=
  model a ρ xs '' solid (1/4)

def height (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) (t : Stage) :=
  extent (step a ρ 0 1 xs t)

def strictLayer (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) (t : Stage) : Set Point :=
  {u | ‖u.2‖ ≤ height a ρ xs t ∧ 1/4 < ‖value t.p t.q u‖}

def openBandFree (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) (w : E) :=
  ∀ xs t ys, ts = xs ++ t :: ys → ∀ u, shellAt a ρ xs t u = w →
    ‖value t.p t.q u‖ ≤ 1/4 ∨ 1/2 ≤ ‖value t.p t.q u‖

def strips (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) :=
  {w : E | ∃ xs t ys, ts = xs ++ t::ys ∧ ∃ u ∈ rigid (height a ρ xs t) t.p t.q,
    shellAt a ρ xs t u = w}

def Nested (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) :=
  ∀ xs t ys, ts = xs ++ t::ys →
    closedTube a ρ (xs ++ [t]) ⊆ model a ρ xs '' {u | ‖u.2‖ < 1/4} ∧
    (∀ u ∈ strictLayer a ρ xs t, shellAt a ρ xs t u ∉ closedTube a ρ ts ∧
      (shellAt a ρ xs t u ∈ outside initial (1/4) ↔ xs = [] ∧ ‖u.2‖ = height a ρ xs t)) ∧
    ∀ us v vs, ts = us ++ v::vs →
      ∀ u ∈ strictLayer a ρ xs t, ∀ w ∈ strictLayer a ρ us v, shellAt a ρ xs t u = shellAt a ρ us v w →
        xs = us ∧ t = v ∧ u = w

abbrev Walls_Stmt : Prop :=
  ∀ {m a ts}, Tower m a ts → ∀ {ρ : ℝ} {C : Book (Model a ρ ts)}, Complete m a ρ ts C →
    Nested a ρ ts ∧
    ∀ w ∈ outside (model a ρ ts) (1/4), openBandFree a ρ ts w ↔
      w ∈ outside initial (1/4) ∨ w ∈ closedTube a ρ ts ∨ w ∈ strips a ρ ts

end Frontier.RudolphWalls10
end
