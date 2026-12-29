module

public import Frontier.RudolphCaps5Band.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Sweep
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

variable {X : Type} [TopologicalSpace X]

/-- Each moving point has a tag in the actual list of stages. Every
stage chart includes all moving points of that tag. -/
def Sweep (D : Book X) (ts : List Stage) (w : ℝ) (avoid innerSet : Set X) :=
  ∃ label : X → Row,
    (∀ s, Clock ts s → ∀ x ∈ innerSet, ¬ Turns D s x → label x ∈ spine ts) ∧
    ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
      ∃ C e, Pattern t.p t.q (velocity ys w) C ∧ Site C D t.after e ∧ Clear e avoid ∧
        (∀ y, label (e y) = row t ∧ e y ∈ innerSet) ∧
        ∀ s, Clock ts s → ∀ x ∈ innerSet, ¬ Turns D s x → label x = row t → x ∈ range e

def Locked {T : Chart} (D : Book ↥(outside T (1/4))) (ts : List Stage) :=
  Sweep D ts 0 (faceSet T (1/4)) univ

abbrev Sweep_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ D, Marked (model a ρ ts) (1/4) 0 D ∧ Locked D ts

abbrev Transport_Stmt : Prop :=
  ∀ {T U : Chart} {s : Bool} {h}, Transports T U (1/4) s h →
    ∀ {A B ts}, Preserves h A B → Locked A ts → Locked B ts ∧ Rooted B ts 0

end
end Frontier.RudolphCaps5Sweep
