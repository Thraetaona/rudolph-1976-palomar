module

public import Frontier.RudolphSurface7WBuild.Proofs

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
namespace Frontier.RudolphCord8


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


open Frontier.RudolphSurface7QSigned
def Attached (s : Bool) (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) {U : Chart} (B : Book ↥(outside U (1/4))) :=
  ∃ (h : C(Model a ρ ts,↥(outside U (1/4)))), Origin B h ∧
    (∀ x z w, x.val = face (model a ρ ts) z w → (h x).val = face U (longitude s z) w) ∧
    ∃ label : ↥(outside U (1/4)) → Row,
      (∀ s, Clock ts s → ∀ x ∈ (univ : Set ↥(outside U (1/4))), ¬ Turns B s x → label x ∈ spine ts) ∧
      ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
        ∃ C e, Pattern t.p t.q (velocity ys 0) C ∧ Site C B t.after e ∧ Clear e (faceSet U (1/4)) ∧
          (∀ y, Lands h (e y) (shellAt a ρ xs t y.val)) ∧
          (∀ y, label (e y) = row t ∧ e y ∈ univ) ∧
          ∀ s, Clock ts s → ∀ x ∈ univ, ¬ Turns B s x → label x = row t → x ∈ range e

abbrev Transfer_Stmt : Prop :=
  ∀ {a ρ ts U} {s : Bool} {h}, Transports (model a ρ ts) U (1/4) s h →
    ∀ {A B}, Preserves h A B → RudolphSurface7PSweep.Fixed a ρ ts A →
    Attached s a ρ ts B

abbrev Forget_Stmt : Prop :=
  ∀ {s a ρ ts U} {B : Book ↥(outside U (1/4))}, Attached s a ρ ts B → Signed a ρ ts B

end Frontier.RudolphCord8
end
