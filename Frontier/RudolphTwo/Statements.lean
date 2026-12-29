module

public import Frontier.RudolphCyclicRank.Statements
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphTwo
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover Frontier.RudolphFieldShift Frontier.RudolphCyclicRank
open scoped unitInterval
noncomputable section

variable {X k : Type} [TopologicalSpace X] [Field k]

def Closed (z : Tri X → k) : Prop :=
  ∀ u : Tet X, z (f0 u) - z (f1 u) + z (f2 u) - z (f3 u) = 0

def δ (b : Edge X → k) (v : Tri X) : k := b (e01 v) + b (e12 v) - b (e02 v)

def Bounded (P : (Tri X → k) → Prop) : Prop :=
  ∃ s : Set (Tri X → k), s.Finite ∧ ∀ z, P z → ∃ y ∈ s, ∃ b : Edge X → k, z-y = δ b

abbrev Classes_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [Finite k] [TopologicalSpace X],
    Bounded (Closed (X := X) (k := k)) ↔ Module.Finite k (H2 k X)

end
end Frontier.RudolphTwo
