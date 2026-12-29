module

public import Mathlib.FieldTheory.Finite.Basic
public import Frontier.RudolphTwo.Statements
public import Mathlib.GroupTheory.PGroup

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphTransfer
open Frontier.RudolphSingular Frontier.RudolphTwo Frontier.RudolphCyclicRank
open scoped unitInterval
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G]

/-- A principal covering. No finiteness or presentation of the base. -/
structure Sheets (q : C(Y,X)) (d : G → C(Y,Y)) : Prop where
  cover : IsCoveringMap q
  onto : Function.Surjective q
  zero : ∀ y, d 0 y = y
  mul : ∀ g h y, d g (d h y) = d (g+h) y
  over : ∀ g y, q (d g y) = q y
  principal : ∀ u v, q u = q v → ∃! g, d g u = v

def right (p : ℕ) (g : G) (v : G → ZMod p) (i : G) := v (i+g)

abbrev Factor_Stmt : Prop :=
  ∀ {G : Type} [AddGroup G] [Finite G] (p : ℕ) [Fact p.Prime], (∀ g : G, p • g = 0) →
    ∀ V : Submodule (ZMod p) (G → ZMod p), V ≠ ⊥ →
      (∀ g, ∀ v ∈ V, right p g v ∈ V) →
      ∃ f : (G → ZMod p) →ₗ[ZMod p] ZMod p, (∃ v ∈ V, f v = 1) ∧
        ∀ g, ∀ v ∈ V, f (right p g v) = f v

abbrev Transfer_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {q : C(Y,X)} {d : G → C(Y,Y)}, Sheets q d →
    ∀ (p : ℕ) [Fact p.Prime], (∀ g : G, p • g = 0) →
      Module.Finite (ZMod p) (H2 (ZMod p) X) → Module.Finite (ZMod p) (H2 (ZMod p) Y)

end
end Frontier.RudolphTransfer
