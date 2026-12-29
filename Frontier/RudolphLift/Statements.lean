module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
Write the possibly noncommutative exterior group additively, in path order.
All coefficients here are ordinary abelian groups. The H² condition uses
the inhomogeneous bar complex with trivial action, in degree two only.
-/
namespace Frontier.RudolphLift

variable {P A V : Type} [AddGroup P] [AddCommGroup A] [AddCommGroup V]

def H2Zero (P : Type) [AddGroup P] : Prop :=
  ∀ {W : Type} [AddCommGroup W] (c : P → P → W),
    (∀ g h k, c g h + c (g+h) k = c h k + c g (h+k)) →
    ∃ q : P → W, ∀ g h, q (g+h) = q g + q h + c g h

structure Meridian (deg : P →+ ℤ) (t : P) : Prop where
  one : deg t = 1
  determines : ∀ {W : Type} [AddCommGroup W] (q : P →+ W), q t = 0 → ∀ g, q g = 0

structure Action (P V : Type) [AddGroup P] [AddCommGroup V] where
  act : P → V →+ V
  zero : ∀ v, act 0 v = v
  law : ∀ g h v, act (g+h) v = act g (act h v)

/-- Trivial action on the successive kernels of δ, modulo the previous one. -/
structure Filtered (U : Action P V) (δ : AddMonoid.End V) (n : ℕ) : Prop where
  nil : ∀ v, (δ ^ n) v = 0
  layer : ∀ j : ℕ, ∀ g v, (δ ^ (j+1)) v = 0 → (δ ^ j) (U.act g v) = (δ ^ j) v

def Cocycle (U : Action P V) (c : P → P → V) : Prop :=
  ∀ g h k, c g h + c (g+h) k = U.act g (c h k) + c g (h+k)

def Primitive (U : Action P V) (c : P → P → V) (t : P) (b : P → V) : Prop :=
  b t = 0 ∧ ∀ g h, b (g+h) = b g + U.act g (b h) + c g h

abbrev Normalize_Stmt : Prop :=
  ∀ {G W : Type} [AddGroup G] [AddCommGroup W] (deg : G →+ ℤ) (t : G)
    (U : Action G W) (δ : AddMonoid.End W) (n : ℕ) (c : G → G → W),
    Meridian deg t → H2Zero G → Filtered U δ n → Cocycle U c →
    ∃! b, Primitive U c t b

/-- a is a crossed abelian coordinate on the exterior group. B is the
equivariant alternating half-bracket, with its factor 1/2 already included. -/
structure HalfData (deg : P →+ ℤ) (t : P) (R : Action P A) (U : Action P V)
    (a : P → A) (B : A →+ A →+ V) : Prop where
  crossed : ∀ g h, a (g+h) = a g + R.act g (a h)
  based : a t = 0
  onKer : ∀ g, deg g = 0 → (∀ u, R.act g u = u) ∧ (∀ v, U.act g v = v)
  alternating : ∀ x, B x x = 0
  equivariant : ∀ g x y, B (R.act g x) (R.act g y) = U.act g (B x y)

/-- Includes the full multiplication law and the action on the cyclic kernel. -/
abbrev EquivariantLift_Stmt : Prop :=
  ∀ {G E W : Type} [AddGroup G] [AddCommGroup E] [AddCommGroup W]
    (deg : G →+ ℤ) (t : G) (R : Action G E) (U : Action G W)
    (δ : AddMonoid.End W) (n : ℕ) (a : G → E) (B : E →+ E →+ W),
    Meridian deg t → H2Zero G → Filtered U δ n → HalfData deg t R U a B →
    ∃! b : G → W, Primitive U (fun g h => B (a g) (R.act g (a h))) t b ∧
      (∀ g h, deg g = 0 → deg h = 0 →
        a (g+h) = a g + a h ∧ b (g+h) = b g + b h + B (a g) (a h)) ∧
      (∀ g, a (t+g-t) = R.act t (a g) ∧ b (t+g-t) = U.act t (b g))

end Frontier.RudolphLift
