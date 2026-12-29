module

public import Frontier.RudolphSurface7DCollect.Proofs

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
namespace Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
open Frontier.RudolphSurface7BTree
open Frontier.RudolphSurface7CTour
open Frontier.RudolphSurface7DCollect Frontier.RudolphSurface6EScan Frontier.RudolphSurface6BArea
variable {k : Type} [Field k]
variable {α : Type} {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


def red : Ink := (1,0)
def blue : Ink := (0,1)

def mark (p q : ℕ) (u : Cell) : Ink :=
  if u.1 = p-1 then
    if u.2 = q-p then red else if u.2 = 0 then blue else 0
  else 0

def see (m : α → Ink) (L : List (Dart α)) :=
  (L.map (Frontier.RudolphSurface6AWord.read m)).filter (· != 0)

abbrev Ink_Stmt : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → p < q → p.Coprime q →
    see (mark p q) (letters p q) = [red,blue,-red,-blue] ∧
    see (mark p q) (back (letters p q)) = [blue,red,-blue,-red]

/-- A single selected layer evaluated in any characteristic. -/
abbrev Charge_Stmt : Prop :=
  ∀ {Q k : Type} [AddGroup Q] [Field k] {p q : ℕ}, 2 ≤ p → p < q → p.Coprime q →
    ∀ (u v : Q →+ k) (e : ℕ → ℕ → Q) (g : Q) (s : Bool) (live : Bool),
    (∀ b c, b < p → c+1 < q →
      let m := if live then mark p q (b,c) else 0
      u (glyph q e g (b,c)) = m.1 ∧ v (glyph q e g (b,c)) = m.2) →
    area u v id (script p q e g s) = if live then (if s then -1 else 1) else 0

end Frontier.RudolphSurface7EInk
end

