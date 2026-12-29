module

public import Frontier.RudolphSurface7KFinish.Proofs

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
namespace Frontier.RudolphSurface7LBand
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


open Complex Frontier.RudolphHandles5Nest

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink



def radial (a b : ℝ) (t : I) := a + t.val*(b-a)
def ring (T : Chart) (r : ℝ) (z : Circle) (x : Circle) := T (x,(r:ℂ)*z)

def Strip {U : Chart} {a} (D : Book ↥(outside U a)) (l r : Circle → E) :=
  ∃ H : C(I × Circle,↥(outside U a)), (∀ x, (H (0,x)).val = l x) ∧
    (∀ x, (H (1,x)).val = r x) ∧ ∀ y, D.phase (H y) = D.phase (H (0,1))

def Band {U : Chart} {a} (D : Book ↥(outside U a)) (T : Chart) (s : ℂ) :=
  ∀ z : Circle, Strip D (ring (resize T s) 4 z) (ring T (1/4) (direction s * z))

def Core {U : Chart} {a} (D : Book ↥(outside U a)) :=
  ∀ z : Circle, Strip D (ring initial (1/4) z) (fun _ => (0,(z:ℂ)))

abbrev ResizeBand_Stmt : Prop :=
  ∀ {T}, Ready T (1/4) → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ 1/4 →
    ∀ {b A}, Marked T (1/4) b A →
      ∃ B, Marked (resize T s) 4 b B ∧ IncAt A B 1 ∧ Band B T s

abbrev Fill_Stmt : Prop :=
  ∀ b, ∃ A, Marked initial (1/4) b A ∧ Core A

abbrev Push_Stmt : Prop :=
  ∀ {T U r s m} {A : Book ↥(outside T r)} {B : Book ↥(outside U s)} {l e},
    IncAt A B m → Strip A l e → Strip B l e

end Frontier.RudolphSurface7LBand
end

