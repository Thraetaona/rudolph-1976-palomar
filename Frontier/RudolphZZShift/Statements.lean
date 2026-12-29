module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphShift

/-- The observed alphabet is finite. No bound on the size of X. -/
abbrev Exchange_Stmt : Prop :=
  ∀ {X B : Type} [Finite B] (f : X → B) (u : X → X),
    (∀ x y, f (u x) = f (u y) → f x = f y) →
    ∀ x y, f x = f y → f (u x) = f (u y)

variable {G W : Type} [AddGroup G] [AddCommGroup W] {n : ℕ}
def sample (R : ℤ → G →+ G) (a : Fin n → G) (f : G →+ W) (z : ℤ) (i : Fin n) :=
  f (R z (a i))

/-- All characters are determined by a single common finite interval of
translates. The subgroup, finite alphabet and group action are arbitrary. -/
abbrev Finite_Stmt : Prop :=
  ∀ {G W : Type} [AddGroup G] [AddCommGroup W] [Finite W] {n : ℕ}
    (R : ℤ → G →+ G) (a : Fin n → G),
    (∀ x, R 0 x = x) → (∀ i j x, R i (R j x) = R (i+j) x) →
    (∀ f : G →+ W, (∀ i z, sample R a f z i = 0) → ∀ x, f x = 0) →
    (∀ f : G →+ W, (∀ x, f (R 1 x) = f x) → ∀ x, f x = 0) →
    Finite (G →+ W) ∧
    ∃ N : ℕ, ∀ f : G →+ W, (∀ z : ℤ, -(N:ℤ) ≤ z → z ≤ N →
      ∀ i, sample R a f z i = 0) → ∀ x, f x = 0

end Frontier.RudolphShift
