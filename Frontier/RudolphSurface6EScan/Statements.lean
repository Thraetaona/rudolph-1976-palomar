module

public import Frontier.RudolphSurface6DTable.Proofs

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
namespace Frontier.RudolphSurface6EScan

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1 Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphSurface6DTable
variable {N : ℕ} {D : Forest N} {Y k Q : Type} [TopologicalSpace Y] [Field k]
  [AddGroup Q] {x : Y}

abbrev Ink := ℤ × ℤ

def scan (m : Q → Ink) (L : List (Dart Q)) : List Ink :=
  (L.map (Frontier.RudolphSurface6AWord.read m)).filter (· != 0)

def bill : List Ink → ℤ
  | [] => 0
  | p :: L => bill L + p.1 * (L.map Prod.snd).sum

def Follows (u v : Q →+ k) (m : Q → Ink) (L : List (Dart Q)) : Prop :=
  ∀ d ∈ L, u d.1 = (m d.1).1 ∧ v d.1 = (m d.1).2 ∧
    ((m d.1).1 = 0 ∨ (m d.1).2 = 0)

abbrev Score_Stmt : Prop :=
  ∀ {Q k : Type} [AddGroup Q] [Field k] {u v : Q →+ k} {m : Q → Ink} {L : List (Dart Q)},
    Follows u v m L → area u v id L = (bill (scan m L) : k)

/-- Read all signed edge itineraries in two integral coordinates.
A crossing need only occur in one copy of one piece. -/
def Cross (D : Forest N) (L : Roads D x) (m : Travel x → Ink) : Prop :=
  ∃ (j : Fin N) (d : Fin (D.copies j)) (a b : ℤ),
    (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    scan m (L j d) = [(a,0),(0,b),(-a,0),(0,-b)] ∧
    ∀ (i : Fin N) (c : Fin (D.copies i)), (i,c.val) ≠ (j,d.val) → scan m (L i c) = []

abbrev Crossing_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k] {x : Y}
    {L : Roads D x} {m : Travel x → Ink} {u v : Travel x →+ k},
    Cross D L m → (∀ i c, Follows u v m (L i c)) → Costs D L u v ≠ 0

end Frontier.RudolphSurface6EScan
end

