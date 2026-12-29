module

public import Frontier.RudolphHandles5Turn.Proofs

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

namespace Frontier.RudolphHandles5Region

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

open Frontier.RudolphHandles5Turn Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

def Plates (U : Family D f) (L : Fin N → Set Y) :=
  ∀ i, ∃ ι : Fin (D.copies i) → C(layer (D.p i) (D.q i),Y),
    L i = ⋃ a, range (ι a) ∧
    (∀ a, Function.Injective (ι a) ∧ ∀ b c t, arcAt (U i) a b c t ∈ range (ι a)) ∧
    ∀ j, j ≠ i → ∀ d b c t, arcAt (U j) d b c t ∉ L i

def Supported (U : Family D f) (L : Fin N → Set Y) :=
  ∀ x : Crop D, ∃ F : C(Y,Circle), (∀ y ∉ L x.1, F y = 1) ∧
    ∀ y : Crop D, turnRead F (picked U y) =
      if y = x then (D.p x.1:ℝ) * (2 * Real.pi) else 0

def Dual (P : Handles D Y) (U : Family D f) (k : Type) [Field k] :=
  ∀ x : Crop D, ∃ z : closed k Y,
    (∀ y : Crop D, lift z.val (picked U y) = if y = x then 1 else 0) ∧
    ∀ t : Fin P.g × Bool, P.node t.1 ≠ x.1 → z.val (P.edge t).toContinuousMap = 0

abbrev Region_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {N S : ℕ} {D : Forest N}
    {f : C(Y,Y)} {U : Family D f}, Numeric D S → Placed U →
    ∃ L : Fin N → Set Y, Plates U L ∧ Supported U L

abbrev Dual_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
    {P : Handles D Y} {U : Family D f} {L : Fin N → Set Y}
    {k : Type} [Field k], Numeric D S → (S:k) ≠ 0 →
    Supported U L → Away P L → Dual P U k

end Frontier.RudolphHandles5Region
end
