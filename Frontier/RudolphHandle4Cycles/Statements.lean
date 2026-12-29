module

public import Frontier.RudolphHandle4Grid.Proofs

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
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Cycles

open Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphCircle FreeAddCommGroup
variable {Y : Type} [TopologicalSpace Y] {n p q : ℕ} {f : C(Y,Y)}
  {k : Type} [Field k]

def strip (B : Bridge f n p q) : C₁ Y :=
  ∑ c ∈ Finset.range q, of (orbit f B.edge (n*(p*c)))

def cell (B : Bridge f n p q) (j : ℕ) : C₁ Y :=
  of (orbit f B.edge j) - of (orbit f B.edge (j+n*q))

def readCell (B : Bridge f n p q) (z : closed k Y) (j : ℕ) :=
  lift z.val (cell B j)

def board (B : Bridge f n p q) (z : closed k Y) (a b c : ℕ) :=
  readCell B z (offset n p q a b c)

/-- Each of these is an integral cycle. The long strip traverses the
entire angular circle p times in the principal branch. -/
abbrev Cycles_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {n p q : ℕ} {f : C(Y,Y)} (B : Bridge f n p q),
    boundary1 (strip B) = 0 ∧ ∀ j, boundary1 (cell B j) = 0

/-- No period, Frobenius, or orientation hypothesis on the cochains. -/
abbrev Loop_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {n p q : ℕ} {f : C(Y,Y)} (B : Bridge f n p q)
    {y : Y} (a : Path y (B.edge 0)), ∃ (u : Path (B.edge 0) (B.edge 1)) (r : Path y y),
    u.toContinuousMap = orbit f B.edge (n*q) ∧
    r = (a.trans ((raw B.edge).trans u.symm)).trans a.symm ∧
    ∀ {k : Type} [Field k] (z : closed k Y) (j : ℕ),
      z.val (orbit f r.toContinuousMap j) = readCell B z j ∧
      readCell B z (j+n*(p*q)) = readCell B z j

abbrev Balance_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {n p q : ℕ} {f : C(Y,Y)} (B : Bridge f n p q)
    {k : Type} [Field k] (z : closed k Y),
    (∃ w, boundary2 w = strip B) →
    Balanced n p q (board B z) ∧ ∀ x : Box n p q,
      readCell B z (index n p q x).val = board B z x.1 x.2.1 x.2.2

end Frontier.RudolphHandle4Cycles
end
