module

public import Frontier.RudolphSurface7OBelt.Proofs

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
namespace Frontier.RudolphSurface7PSweep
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

def Tracks (a : ℕ → ℂ) (ρ : ℝ) (j : ℕ) (d : ℂ) (T : Chart)
    {U : Chart} (D : Book ↥(outside U (1/4))) (ts : List Stage) (w : ℝ) (avoid innerSet : Set ↥(outside U (1/4))) :=
  ∃ label : ↥(outside U (1/4)) → Row,
    (∀ s, Clock ts s → ∀ x ∈ innerSet, ¬ Turns D s x → label x ∈ spine ts) ∧
    ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
      ∃ C e, Pattern t.p t.q (velocity ys w) C ∧ Site C D t.after e ∧ Clear e avoid ∧
        (∀ x, (e x).val = resize (nest a ρ j d xs T) (step a ρ j d xs t) x.val) ∧
        Band D (nest a ρ j d xs T) (step a ρ j d xs t) ∧
        (∀ y, label (e y) = row t ∧ e y ∈ innerSet) ∧
        ∀ s, Clock ts s → ∀ x ∈ innerSet, ¬ Turns D s x → label x = row t → x ∈ range e


def Fixed (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage)
    (D : Book ↥(outside (model a ρ ts) (1/4))) :=
  Core D ∧ Tracks a ρ 0 1 initial D ts 0 (faceSet (model a ρ ts) (1/4)) univ

abbrev Sweep_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ D, Marked (model a ρ ts) (1/4) 0 D ∧ Fixed a ρ ts D

abbrev Read_Stmt : Prop :=
  ∀ {a ρ ts D}, Fixed a ρ ts D →
    Locked D ts ∧ ∃ label, ChainSites a ρ 0 1 initial D ts 0 label univ

end Frontier.RudolphSurface7PSweep
end

