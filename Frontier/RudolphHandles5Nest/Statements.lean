module

public import Frontier.RudolphHandles5Socket.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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

namespace Frontier.RudolphHandles5Nest

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink

variable {X : Type} [TopologicalSpace X]

/-- A function on points distinguishes all shells by their rows, including
all points on their two rims. It need not be continuous. -/
def Tagged (D : Book X) (ts : List Stage) (b : ℝ) (avoid : Set X)
    (label : X → Row) (inside : Set X) :=
  ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
    ∃ C e, Pattern t.p t.q (velocity ys b) C ∧ Site C D t.after e ∧ Clear e avoid ∧
      ∀ y, label (e y) = row t ∧ e y ∈ inside

def Rooted {T : Chart} (D : Book ↥(outside T (1/4))) (ts : List Stage) (b : ℝ) :=
  ∃ label, Tagged D ts b (faceSet T (1/4)) label univ

abbrev Nest_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ b, ∃ D, Marked (model a ρ ts) (1/4) b D ∧ Rooted D ts b

abbrev Sign_Stmt : Prop :=
  ∀ {T U : Chart} {s : Bool} {h}, Transports T U (1/4) s h →
    ∀ {A B ts b}, Preserves h A B → Rooted A ts b → Rooted B ts b

end Frontier.RudolphHandles5Nest
end
