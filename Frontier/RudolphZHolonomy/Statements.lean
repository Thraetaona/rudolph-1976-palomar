module

public import Frontier.RudolphXChains.Statements
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZHolonomy
open Frontier.RudolphLift Frontier.RudolphXChains

variable {P A V : Type} [AddGroup P] [AddCommGroup A] [AddCommGroup V]

/-- Product of handle commutators in traversal order. Each handle
generator is based using the path to its own piece. -/
def word : List (P × P) → P
  | [] => 0
  | (x,y) :: l => (x+y-(y+x)) + word l

def wedges (B : A →+ A →+ V) : List (A × A) → V
  | [] => 0
  | (x,y) :: l => B x y - B y x + wedges B l

def ab (a : P → A) (l : List (P × P)) : List (A × A) :=
  l.map fun z => (a z.1,a z.2)

def based (deg : P →+ ℤ) (l : List (P × P)) : Prop :=
  ∀ z ∈ l, deg z.1 = 0 ∧ deg z.2 = 0

abbrev Deck_Stmt : Prop :=
  ∀ {G I J K E C : Type} [AddGroup G] [AddCommGroup E] [AddCommGroup C]
    (X : Faces G I J K) (deg : G →+ ℤ) (t : G) (R : Action G E) (U : Action G C)
    (δ : AddMonoid.End C) (n : ℕ) (a : G → E) (B : E →+ E →+ C),
    CircleHomology X deg t → Filtered U δ n → HalfData deg t R U a B →
    (∀ u, ∃ g, deg g = 0 ∧ a g = u) → Function.Surjective (wedges B) →
    ∃ b : G → C, b t = 0 ∧
      (∀ g h, deg g = 0 → deg h = 0 →
        a (g+h) = a g + a h ∧ b (g+h) = b g + b h + B (a g) (a h)) ∧
      (∀ g, a (t+g-t) = R.act t (a g) ∧ b (t+g-t) = U.act t (b g)) ∧
      (∀ u v, ∃ g, deg g = 0 ∧ a g = u ∧ b g = v) ∧
      (∀ l, based deg l → deg (word l) = 0 ∧ a (word l) = 0 ∧ b (word l) = wedges B (ab a l))

/-- For one seam take τ to be the M-step permutation of its actual
copies. On those copies M acts as a backward unit step modulo n. -/
abbrev Average_Stmt : Prop :=
  ∀ {k W I : Type} [Field k] [AddCommGroup W] [Module k W] [Fintype I]
    (τ : Equiv.Perm I) (s : ℕ) (u : I → W), (s : k) ≠ 0 →
    (∀ i, (τ ^ s) i = i) → (∀ i j, ∃ m : ℕ, (τ ^ m) i = j) →
    ∀ i, (Fintype.card I : k) • ((s : k)⁻¹ • ∑ j ∈ Finset.range s, u ((τ ^ j) i)) =
      ∑ j, u j

/-- The endpoint change is a product of conjugated powers of the
individual seams. Signed winding numbers can be arbitrary. -/
def crossings (M : ℕ) : List (P × P × ℤ) → P
  | [] => 0
  | (a,z,w) :: l => (a + (((M:ℤ)*w) • z) - a) + crossings M l

abbrev Collar_Stmt : Prop :=
  ∀ {G F : Type} [AddGroup G] (ℓ M s : ℕ) (a : G → G) (U : F → F)
    (lift : G ≃ F) (l : List (G × G × ℤ)),
    ℓ ∣ M → (∀ g : G, ℓ • g = 0) → (∀ g, a^[s] g = g) →
    (∀ g, U^[s] (lift g) = lift (a^[s] g + crossings M l)) →
    ∀ y, U^[s] y = y

end Frontier.RudolphZHolonomy
