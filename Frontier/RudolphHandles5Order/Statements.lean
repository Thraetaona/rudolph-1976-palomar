module

public import Frontier.RudolphHandles5Tree.Proofs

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

namespace Frontier.RudolphHandles5Order

open Frontier.RudolphZHolonomy Frontier.RudolphSeamOrbit
variable {N S g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
  {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}

open Frontier.RudolphHandles5Tree

def Cap (D : Forest N) (t : ∀ i, Fin (D.copies i) → Q) :=
  ∃ (roots : List (Fin N)) (o : ∀ i, Fin (D.copies i)),
    (∀ i, roots.count i = if D.root i = i then 1 else 0) ∧
    (roots.map fun i => t i (o i)).sum = 0

abbrev Order_Stmt : Prop :=
  ∀ {N S g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
    {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}
    {p : Blocks D g}, Numeric D S → Spans D node φ t p → Cap D t →
    ∃ e : Equiv.Perm (Fin g), word (records φ (List.ofFn e)) = 0

def reorder (φ : Fin g × Bool → Q) (e : Equiv.Perm (Fin g)) (t : Fin g × Bool) :=
  φ (e t.1,t.2)

abbrev Reorder_Stmt : Prop :=
  ∀ {N g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
    {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}
    {p : Blocks D g}, Spans D node φ t p → ∀ e : Equiv.Perm (Fin g),
    Spans D (node ∘ e) (reorder φ e) t (fun i c => (p i c).map e.symm)

end Frontier.RudolphHandles5Order
end
