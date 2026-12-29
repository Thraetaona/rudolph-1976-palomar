module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6AWord

variable {α Q : Type} [AddGroup Q]

abbrev Dart (α : Type) := α × Bool

def rev (d : Dart α) : Dart α := (d.1,!d.2)

def Paired (L : List (Dart α)) : Prop :=
  ∀ d, L.count d = L.count (rev d)

def read (f : α → Q) (d : Dart α) : Q := if d.2 then f d.1 else -f d.1

def walk (f : α → Q) (L : List (Dart α)) : Q := (L.map (read f)).sum

/-- The bound uses both occurrences of each letter. Repeated labels and
cancellations are allowed. Products are taken in traversal order. -/
abbrev Extract_Stmt : Prop :=
  ∀ {α Q : Type} [AddGroup Q] (f : α → Q) (L : List (Dart α)), Paired L →
    ∃ H : List (Q × Q), word H = walk f L ∧ 4 * H.length ≤ L.length

abbrev Surgery_Stmt : Prop :=
  ∀ {Q : Type} [AddGroup Q] (x a y b c d : Q),
    x + (a + (y + (b + (-x + (c + (-y + d)))))) =
      word [(x - b - c, c + b + a + y - c)] + (c + b + a + d)

end Frontier.RudolphSurface6AWord
end

