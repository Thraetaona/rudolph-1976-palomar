module

public import Frontier.RudolphHandles5Detect.Proofs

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

namespace Frontier.RudolphHandles5Turn

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

/-- Integer periods normalized by one full turn, before any field choice. -/
def Measures (F : C(Y,Circle)) (l : C₁ Y →+ ℤ) :=
  ∀ c, boundary1 c = 0 → turnRead F c = (l c:ℝ) * (2 * Real.pi)

abbrev Turn_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (F : C(Y,Circle)),
    ∃ l : C₁ Y →+ ℤ, Measures F l ∧
      ∀ k : Type, ∀ _ : Field k, ∃ z : closed k Y, ∀ c, lift z.val c = (l c:k)

/-- Foreign edges may be based anywhere. Their integral classes must
be represented by sums of edges outside the given region. -/
def Away (P : Handles D Y) (L : Fin N → Set Y) : Prop :=
  ∀ (t : Fin P.g × Bool) i, P.node t.1 ≠ i →
    of (P.edge t).toContinuousMap ∈ generated
      {d | ∃ e : Edge Y, d = of e ∧ ∀ s, e s ∉ L i}

abbrev Away_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {N : ℕ} {D : Forest N}
    {P : Handles D Y} {L : Fin N → Set Y}, Away P L →
    ∀ (t : Fin P.g × Bool) i, P.node t.1 ≠ i →
    ∀ F : C(Y,Circle), (∀ y ∉ L i, F y = 1) →
      turnRead F (of (P.edge t).toContinuousMap) = 0

end Frontier.RudolphHandles5Turn
end
