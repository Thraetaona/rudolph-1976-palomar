module

public import Frontier.RudolphHandles5Probe.Proofs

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

namespace Frontier.RudolphHandles5Rank

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

variable {Y : Type} [TopologicalSpace Y] {N : ℕ} {D : Forest N} {f : C(Y,Y)}

def arcAt {n p q : ℕ} (U : Bridge f n p q) (a : Fin n) (b : Fin p) (c : Fin (q-1)) : Edge Y :=
  orbit f U.edge (offset n p q a b c)

/-- Disjoint normalized layers only near the test arcs. Other layers need
not be connected, and no homology conditions are imposed on the page. -/
def Placed (U : Family D f) : Prop :=
  ∀ i (a : Fin (D.copies i)), ∃ (z : Circle) (ι : C(layer (D.p i) (D.q i),Y)),
    (z:ℂ)^(D.q i) = -1 ∧ Function.Injective ι ∧
    (∀ x, ¬rim (D.p i) (D.q i) x → ι x ∈ interior (range ι)) ∧
    (∀ (b : Fin (D.p i)) (c : Fin (D.q i-1)) (t : I), ∃ x : layer (D.p i) (D.q i), x.val.val = track (D.p i) (D.q i) z b.val c.val t ∧
      ι x = arcAt (U i) a b c t) ∧
    ∀ j (d : Fin (D.copies j)), (i, a.val) ≠ (j,d.val) →
      ∀ b c t, arcAt (U j) d b c t ∉ range ι

def turnRead (F : C(Y,Circle)) : C₁ Y →+ ℝ :=
  RudolphMeridianLog.changeArg.comp (push₁ F)

/-- A distinct supported winding test even for repeated opposite profiles. -/
abbrev Diagonal_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {N S : ℕ} {D : Forest N}
    {f : C(Y,Y)} {U : Family D f}, Numeric D S → Placed U →
    ∀ x : Crop D, ∃ F : C(Y,Circle),
      ∀ y : Crop D, turnRead F (picked U y) =
        if y = x then (D.p x.1:ℝ) * (2 * Real.pi) else 0

abbrev Rank_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {N S : ℕ} {D : Forest N}
    {f : C(Y,Y)} {U : Family D f}, Numeric D S → Placed U → Independent U

end Frontier.RudolphHandles5Rank
end
