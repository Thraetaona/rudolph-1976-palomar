module

public import Frontier.RudolphHandles5Attach.Proofs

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

namespace Frontier.RudolphHandles5Tree

open Frontier.RudolphZHolonomy Frontier.RudolphSeamOrbit
variable {N S g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
  {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}

abbrev Blocks (D : Forest N) (g : ℕ) := ∀ i, Fin (D.copies i) → List (Fin g)

def Own (D : Forest N) (node : Fin g → Fin N) (p : Blocks D g) : Prop :=
  ∀ i v, (∑ c, (p i c).count v) = if node v = i then 1 else 0

def Budget (D : Forest N) (p : Blocks D g) : Prop :=
  ∀ i c, 2 * (p i c).length ≤ (D.p i - 1) * (D.q i - 1)

/-- A complementary piece has one exterior boundary and either no
incoming holes or one hole per assigned child copy, in boundary order. -/
def Equations (D : Forest N) (φ : Fin g × Bool → Q) (t : ∀ i, Fin (D.copies i) → Q)
    (p : Blocks D g) : Prop :=
  ∀ i,
    ((∀ j, D.Below i j → j = i) ∧ ∀ c, word (records φ (p i c)) = t i c) ∨
    ∃ j, D.root j = D.root i ∧ D.copies i < D.copies j ∧
      (∀ k, D.Below k j → k ≠ j → D.Below k i) ∧
      ∃ holes : Fin (D.copies i) → List (Fin (D.copies j)),
        (∀ d, (∑ c, (holes c).count d) = 1) ∧
        ∀ c, word (records φ (p i c)) + ((holes c).map (t j)).sum = t i c

def Spans (D : Forest N) (node : Fin g → Fin N) (φ : Fin g × Bool → Q)
    (t : ∀ i, Fin (D.copies i) → Q) (p : Blocks D g) : Prop :=
  (∀ i v, (∑ c, (p i c).count v) = if D.Below i (node v) then 1 else 0) ∧
  ∀ i c, word (records φ (p i c)) = t i c

abbrev Expand_Stmt : Prop :=
  ∀ {N S g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
    {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}
    {p : Blocks D g}, Numeric D S → S ≠ 0 → Own D node p → Equations D φ t p →
    ∃ parts : Blocks D g, Spans D node φ t parts

abbrev Bound_Stmt : Prop :=
  ∀ {N g : ℕ} {D : Forest N} {node : Fin g → Fin N} {p : Blocks D g},
    Own D node p → Budget D p → 2 * g ≤ Fintype.card (Crop D)

end Frontier.RudolphHandles5Tree
end
