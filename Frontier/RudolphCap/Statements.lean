module

public import Frontier.RudolphCocycles.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCap
open Frontier.RudolphSingular Frontier.RudolphCocycles
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two geometric tests for the attaching region. In the filling,
the collapse moves a disk to one point of its boundary. Any overlap
point reaches a fixed point inside the overlap. The second homotopy
moves an open neighborhood of the old piece into that piece. -/
structure Cap (A S : Set X) : Prop where
  collapse : ∃ J : C(I × ↥S,X), (∀ y, J (0,y) = y.val) ∧ (∀ y, J (1,y) ∈ A) ∧
    ∀ y : ↥S, y.val ∈ A → ∃ u : Edge ↥S, u 0 = y ∧ (∀ t, (u t).val ∈ A) ∧
      ∀ t, J (t,u 1) = (u 1).val
  move : ∃ H : C(I × X,X), (∀ x, H (0,x) = x) ∧
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      (∀ x ∈ U, H (1,x) ∈ A) ∧ (∀ x ∈ V, H (1,x) ∈ S)

/-- Elementwise vanishing tested on all singular paths in the subspace. -/
def ExactOn {k : Type} [Field k] (z : closed k Y) (A : Set Y) : Prop :=
  ∃ f : Y → k, ∀ u : Edge Y, (∀ t, u t ∈ A) → z.val u = f (u 1) - f (u 0)

/-- Applies simultaneously to all components of an arbitrary cover. -/
abbrev Cap_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A S : Set X}, Cap A S →
    ∀ {p : Y → X}, IsCoveringMap p → ∀ {k : Type} [Field k] (z : closed k Y),
      ExactOn z (p ⁻¹' A) → z ∈ coboundary k Y

end
end Frontier.RudolphCap
