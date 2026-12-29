module

public import Frontier.RudolphBelt9.Proofs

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
namespace Frontier.RudolphPanel9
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

open Frontier.RudolphReturn7F Frontier.RudolphReturn7B Frontier.RudolphReturn7A
open Frontier.RudolphSurface7UJoint Frontier.RudolphWide9
open Frontier.RudolphBelt9

def SliceLayer (T : Chart) (s : ℂ) (p q : ℕ) :=
  resize T s '' layer (extent s) p q

def Split (T : Chart) (s : ℂ) (p q : ℕ) :=
  s ≠ 0 ∧ 4 ≤ extent s ∧ Tube (resize T s) (extent s) ∧
  outside (cable (resize T s) p q) (1/4) = outside T (1/4) ∪ SliceLayer T s p q ∧
  (∀ y ∈ layer (extent s) p q, resize T s y ∈ outside T (1/4) ↔ ‖y.2‖ = extent s) ∧
  ∀ y ∈ layer (extent s) p q, resize T s y ∈ cable (resize T s) p q '' solid (1/4) ↔
    ‖value p q y‖ = 1/4

def Runs (T : Chart) (s : ℂ) (p q n : ℕ) {U : Chart} (D : Book ↥(outside U (1/4))) :=
  ∃ c : Circle, ∀ y ∈ layer (extent s) p q,
    ∃ x : ↥(outside U (1/4)), x.val = resize T s y ∧
      D.phase x = c * direction (value p q y) ^ n ∧
      (1/2 ≤ ‖value p q y‖ → ∀ t, (D.flow.go (t,x)).val = resize T s (spin p q (t/n) y))

abbrev Split_Stmt : Prop :=
  ∀ {T}, Ready T (1/4) → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ 1/4 →
    ∀ {p q : ℕ}, 0 < p → p.Coprime q → Split T s p q

abbrev Layer_Stmt : Prop :=
  ∀ {T}, Ready T (1/4) → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ 1/4 →
    ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ {B}, Marked (resize T s) 4 (p/q:ℝ) B → Belt T s (p/q:ℝ) B →
    ∀ {D : Book ↥(outside (cable (resize T s) p q) (1/4))}, IncAt B D p →
    ∀ {C e b}, Pattern p q b C → Site C D 1 e →
    (∀ x, (e x).val = resize T s x.val) → Runs T s p q 1 D

end Frontier.RudolphPanel9
end
