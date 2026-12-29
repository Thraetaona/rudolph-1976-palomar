module

public import Frontier.RudolphDual4Shift.Proofs
public import Frontier.RudolphDual4Rank.Proofs
public import Frontier.RudolphFlux.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Tails
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphStokes
  Frontier.RudolphFlux Frontier.RudolphCyclicRank Frontier.RudolphStep
noncomputable section
variable {k X D : Type} [Field k] [TopologicalSpace X] [TopologicalSpace D]

/-- The integral deck subgroup used here may have any finite index in
the deck group of the original compact base. -/
structure Shifts (t : ℤ → C(X,X)) : Prop where
  zero : ∀ x, t 0 x = x
  add : ∀ a b x, t a (t b x) = t (a+b) x

def Short (t : ℤ → C(X,X)) (f : C(D,X) → k) : Prop :=
  ∀ a, (Function.support (fun n => f ((t n).comp a))).Finite

def Level (t : ℤ → C(X,X)) (h : X → ℝ) : Prop :=
  ∀ n x, h (t n x) = h x - n

abbrev Primitive_Stmt : Prop :=
  ∀ {k X : Type} [Field k] [TopologicalSpace X] {t : ℤ → C(X,X)},
    Shifts t → Module.Finite k (H2 k X) → ∀ f : Tri X → k,
    Short t f → (∀ d, delta f d = 0) → ∃ g, f = dg g

/-- Any cocycle with finite support on each deck orbit is the jump of a
single ordinary edge class modulo a coboundary with the same support property. -/
abbrev Jump_Stmt : Prop :=
  ∀ {k X : Type} [Field k] [TopologicalSpace X] {t : ℤ → C(X,X)} {h : X → ℝ},
    Shifts t → Level t h → Module.Finite k (H2 k X) → ∀ f : Tri X → k,
    Short t f → (∀ d, delta f d = 0) →
      ∃ (z : closed k X) (q : Edge X → k), Short t q ∧ f = jump h z.val + dg q

abbrev Exact_Stmt : Prop :=
  ∀ {k X : Type} [Field k] [TopologicalSpace X] {t : ℤ → C(X,X)} {h : X → ℝ},
    Level t h → ∀ z ∈ exacts k X, ∃ q : Edge X → k, Short t q ∧ jump h z.val = dg q

end
end Frontier.RudolphDual4Tails
