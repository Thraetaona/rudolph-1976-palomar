module

public import Frontier.RudolphSurface7AGrid.Proofs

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
namespace Frontier.RudolphSurface7BTree
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
variable {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


def row (q : ℕ) (e : ℕ → ℕ → Q) (b : ℕ) :=
  ((List.range q).map (e b)).sum

def change (q : ℕ) (e : ℕ → ℕ → Q) (b c : ℕ) :=
  row (c%q) e 0 + e b c - row ((c+1)%q) e 0

def thread (p q : ℕ) (e : ℕ → ℕ → Q) :=
  ((List.range (p*q)).map fun j => e (j%p) (j%q)).sum

abbrev Change_Stmt : Prop :=
  ∀ {Q : Type} [AddGroup Q] (p q : ℕ) (e : ℕ → ℕ → Q),
    thread p q (change q e) = thread p q e ∧
    (∀ b, row q (change q e) b = row q e b) ∧
    ∀ c, c+1 < q → change q e 0 c = 0

/-- Every normalized nonterminal edge has a common site access,
even after an arbitrary simultaneous change of base. -/
abbrev Access_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {p q : ℕ}
    {f : C(ℝ,Y)} {S : Set Y} {E : ℕ → ℕ → Edge Y},
    Grid p q f S E → ∀ {x : Y} (a : ∀ z, Path x z) (g : Travel x),
      let e := fun b c => label a (E b c)
      ∃ y ∈ S, ∃ d : Path x y, ∀ b c, c+1 < q →
        Along S d (g + change q e b c - g)

end Frontier.RudolphSurface7BTree
end

