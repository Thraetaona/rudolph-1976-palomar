module

public import Frontier.RudolphHandles5Region.Proofs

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

namespace Frontier.RudolphHandles5Recover

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

open Frontier.RudolphHandles5Turn Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

open Frontier.RudolphHandles5Region Frontier.RudolphLocal5

def Local (P : Handles D Y) (U : Family D f) (k : Type) [Field k] :=
  ∀ (z : closed k Y) (i : Fin N),
    (∀ t : Fin P.g × Bool, P.node t.1 = i → z.val (P.edge t).toContinuousMap = 0) →
    ∀ x : Box (D.copies i) (D.p i - 1) (D.q i - 1), lift z.val (picked U ⟨i,x⟩) = 0

abbrev Recover_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {N : ℕ} {D : Forest N} {f : C(Y,Y)}
    {P : Handles D Y} {U : Family D f} {k : Type} [Field k],
    Function.Injective (P.rows k) → 2 * P.g ≤ Fintype.card (Crop D) → Dual P U k →
    Function.Bijective (P.rows k) ∧ Local P U k ∧
    ∀ v : Crop D → k, ∃ z : closed k Y, ∀ x, lift z.val (picked U x) = v x

abbrev Test_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y]
    {N S : ℕ} {D : Forest N} {f : C(Y,Y)} {U : Family D f},
    Thick (Y × Circle) → Numeric D S → Placed U →
    (∀ i, ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U i)) →
    ∃ L : Fin N → Set Y, Plates U L ∧ Supported U L ∧
    ∀ P : Handles D Y, P.relation → 2 * P.g ≤ Fintype.card (Crop D) → Away P L →
    ∀ k : Type, ∀ _ : Field k, (S:k) ≠ 0 → Sees P k →
      ∃ T : Tests P f k, ∀ z : closed k Y, ∀ i j, samples T z i j = readCell (U i) z j

end Frontier.RudolphHandles5Recover
end
