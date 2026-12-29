module

public import Frontier.RudolphPanel9.Proofs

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
namespace Frontier.RudolphTower9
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

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7QSigned
  Frontier.RudolphSurface7UJoint Frontier.RudolphReturn7F

open Frontier.RudolphSurface7VRound Frontier.RudolphWide9 Frontier.RudolphPanel9

def Detailed (a : ℕ → ℂ) (ρ : ℝ) (j : ℕ) (d : ℂ) (T : Chart)
    {U : Chart} (D : Book ↥(outside U (1/4))) (ts : List Stage) :=
  (outside U (1/4) = outside T (1/4) ∪
    {x | ∃ xs t ys, ts = xs ++ t::ys ∧
      x ∈ SliceLayer (nest a ρ j d xs T) (step a ρ j d xs t) t.p t.q}) ∧
  ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
    let V := nest a ρ j d xs T
    let s := step a ρ j d xs t
    RudolphPanel9.Split V s t.p t.q ∧ RudolphPanel9.Runs V s t.p t.q t.after D

def Complete (m : ℕ) (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) (D : Book (Model a ρ ts)) :=
  Detailed a ρ 0 1 initial D ts ∧
  ∃ A, Marked initial (1/4) (velocity ts 0) A ∧ IncAt A D m ∧
    (∀ x, A.phase x = direction x.val.2) ∧
    ∀ t x, (A.flow.go (t,x)).val = rotate (velocity ts 0) t x.val

abbrev Tower_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ D, Marked (model a ρ ts) (1/4) 0 D ∧
      Whole a ρ ts D ∧ Complete m a ρ ts D

end Frontier.RudolphTower9
end
