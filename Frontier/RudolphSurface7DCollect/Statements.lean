module

public import Frontier.RudolphSurface7CTour.Proofs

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
namespace Frontier.RudolphSurface7DCollect
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
open Frontier.RudolphSurface7BTree
open Frontier.RudolphSurface7CTour
variable {α : Type} {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


def outer (p q : ℕ) (s : Bool) :=
  let h := (tour p q).flatMap (hole q)
  if s then h.reverse else h

def move (g w : Q) := g + w - g

def glyph (q : ℕ) (e : ℕ → ℕ → Q) (g : Q) (u : Cell) :=
  move g (change q e u.1 u.2)

def script (p q : ℕ) (e : ℕ → ℕ → Q) (g : Q) (s : Bool) :=
  paint (glyph q e g) (signed s (letters p q))

abbrev Cut_Stmt : Prop :=
  ∀ {Q : Type} [AddGroup Q] {q : ℕ} (e : ℕ → ℕ → Q) (b c : ℕ), c < q →
    change q e b c = walk (glyph q e 0) (cut q (b,c)) +
      ((hole q (b,c)).map (row q e)).sum

/-- Factor the actual signed traversal without commuting any hole past
another. The sign switch reverses the list of holes. -/
abbrev Collect_Stmt : Prop :=
  ∀ {Q : Type} [AddGroup Q] {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ (e : ℕ → ℕ → Q) (g : Q) (s : Bool),
      (outer p q s).Perm (List.range p) ∧
      ∃ h : ℕ → Q, walk id (script p q e g s) =
        g - orient s (thread p q e) - g -
        ((outer p q s).map fun b => move (h b) (-orient s (row q e b))).sum

end Frontier.RudolphSurface7DCollect
end

