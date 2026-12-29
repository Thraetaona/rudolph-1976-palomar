module

public import Frontier.RudolphSurface6CPaths.Proofs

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
namespace Frontier.RudolphSurface6DTable

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1 Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphHandles5Tree
  Frontier.RudolphSeamOrbit Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect
variable {N : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k] {x : Y}

abbrev Table (D : Forest N) (Q : Type) := ∀ i, Fin (D.copies i) → List (Q × Q)

/-- Each serial number belongs to one copy of one piece. -/
abbrev Pack_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {Q : Type} (H : Table D Q),
    ∃ (g : ℕ) (node : Fin g → Fin N) (b : Blocks D g) (w : Fin g → Q × Q),
      Own D node b ∧
      (∀ i c, (b i c).map w = H i c) ∧
      (∀ j, ∃ c, w j ∈ H (node j) c) ∧
      ∀ {k : Type} [AddCommMonoid k] (f : Q × Q → k),
        ∑ j, f (w j) = ∑ i, ∑ c, ((H i c).map f).sum

abbrev Roads (D : Forest N) {Y : Type} [TopologicalSpace Y] (x : Y) :=
  ∀ i, Fin (D.copies i) → List (Dart (Travel x))

def Costs (D : Forest N) (L : Roads D x) (u v : Travel x →+ k) :=
  ∑ i, ∑ c, area u v id (L i c)

def Good (D : Forest N) (A : Fin N → Set Y) (L : Roads D x) :=
  ∀ i c, Local (A i) (L i c) ∧ Paired (L i c) ∧
    (L i c).length ≤ 2 * ((D.p i - 1) * (D.q i - 1))

/-- No handles are part of the input. Supported paired traversals alone
produce the based handles with their correct local word and alternating test. -/
abbrev Assemble_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k] {x : Y}
    {A : Fin N → Set Y} {L : Roads D x}
    {z w : closed k Y} {u v : Travel x →+ k},
    Good D A L → Reads z u → Reads w v → Costs D L u v ≠ 0 →
    ∃ (g : ℕ) (a b : Fin g → Path x x) (node : Fin g → Fin N) (q : Blocks D g),
      let P : Handles D Y := ⟨x,g,a,b,node⟩
      Own D node q ∧ Budget D q ∧ Attached P A ∧ Sees P k ∧
      ∀ i c, word (records (fun j => cls (P.edge j)) (q i c)) = walk id (L i c)

end Frontier.RudolphSurface6DTable
end

