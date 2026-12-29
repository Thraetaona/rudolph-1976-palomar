module

public import Frontier.RudolphSurface6EScan.Proofs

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
namespace Frontier.RudolphSurface6FMark

open Frontier.RudolphZRoots Frontier.RudolphPhase Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1 Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphSurface6DTable
  Frontier.RudolphSurface6EScan Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Tests
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Region Frontier.RudolphHandles5Turn
  Frontier.RudolphWinding Frontier.RudolphXPage Frontier.RudolphCircle FreeAddCommGroup
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandles5Rank
variable {N S : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k]
  {x : Y} {f : C(Y,Y)} {U : Family D f} {A : Fin N → Set Y}

/-- Coefficient at one specified cropped cell, computed over the integers.
We allow arbitrary fillers and all edges away from this cell's site.
No basis or spanning property is presumed. -/
def Others (U : Family D f) (A : Fin N → Set Y) (e : Crop D) : Set (C₁ Y) :=
  {c | (∃ t, t ≠ e ∧ c = picked U t) ∨ ∃ p : Edge Y, c = of p ∧ ∀ s, p s ∉ A e.1}

def Mark (U : Family D f) (A : Fin N → Set Y) (e : Crop D) (g : Travel x) (a : ℤ) :=
  ∃ l : Path x x, cls l = g ∧
    of l.toContinuousMap - a • picked U e ∈ generated (Others U A e)

def Interlace (U : Family D f) (A : Fin N → Set Y) (L : Roads D x) :=
  ∃ (e r : Crop D) (m : Travel x → Ink), Cross D L m ∧
    ∀ i c, ∀ d ∈ L i c,
      Mark U A e d.1 (m d.1).1 ∧ Mark U A r d.1 (m d.1).2 ∧
      ((m d.1).1 = 0 ∨ (m d.1).2 = 0)

abbrev Probe_Stmt : Prop :=
  ∀ {N S : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k]
    {f : C(Y,Y)} {U : Family D f} {A : Fin N → Set Y},
    Numeric D S → (S:k) ≠ 0 → Supported U A → ∀ e : Crop D, ∃ z : closed k Y,
      ∀ {x : Y} {g : Travel x} {a : ℤ}, Mark U A e g a →
      ∀ u : Travel x →+ k, Reads z u → u g = a

abbrev Find_Stmt : Prop :=
  ∀ {N S : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [T2Space Y] [Field k]
    {x : Y} {f : C(Y,Y)} {U : Family D f} {A : Fin N → Set Y} {L : Roads D x},
    Numeric D S → (S:k) ≠ 0 → Sections U A → Interlace U A L →
    ∃ (z w : closed k Y) (u v : Travel x →+ k), Reads z u ∧ Reads w v ∧ Costs D L u v ≠ 0

end Frontier.RudolphSurface6FMark
end

