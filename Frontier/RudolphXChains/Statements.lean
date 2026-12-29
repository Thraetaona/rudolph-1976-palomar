module

public import Frontier.RudolphLift.Statements
public import Mathlib.GroupTheory.FreeAbelianGroup

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXChains
open FreeAddCommGroup Frontier.RudolphLift

/-- Edges 01,12,02 and faces 123,023,013,012 of a singular complex.
The edge labelling uses one path from the base point to each vertex.
The group law is written additively in traversal order. -/
structure Faces (P E F D : Type) where
  a : F → E
  b : F → E
  c : F → E
  f0 : D → F
  f1 : D → F
  f2 : D → F
  f3 : D → F
  lab : E → P
  rep : P → E

variable {P E F D : Type} [AddGroup P] (X : Faces P E F D)

noncomputable def d2 : FreeAddCommGroup F →+ FreeAddCommGroup E :=
  lift fun f => of (X.a f) + of (X.b f) - of (X.c f)

noncomputable def d3 : FreeAddCommGroup D →+ FreeAddCommGroup F :=
  lift fun d => of (X.f0 d) - of (X.f1 d) + of (X.f2 d) - of (X.f3 d)

/-- Only low-dimensional incidence, loop representatives, and integral
homology conditions. No assumptions on group cochains with any coefficients. -/
structure CircleHomology (deg : P →+ ℤ) (t : P) : Prop where
  edge : ∀ g, X.lab (X.rep g) = g
  face : ∀ f, X.lab (X.a f) + X.lab (X.b f) = X.lab (X.c f)
  tetra : ∀ d, X.a (X.f0 d) = X.b (X.f3 d) ∧ X.b (X.f0 d) = X.b (X.f1 d) ∧
    X.a (X.f1 d) = X.c (X.f3 d) ∧ X.a (X.f2 d) = X.a (X.f3 d) ∧
    X.b (X.f2 d) = X.c (X.f0 d)
  disk : ∀ g h, ∃ f, X.a f = X.rep g ∧ X.b f = X.rep h ∧ X.c f = X.rep (g+h)
  one : deg t = 1
  h1 : ∀ g, ∃ y, d2 X y = of (X.rep g) - deg g • of (X.rep t)
  h2 : ∀ y, d2 X y = 0 → ∃ z, d3 X z = y

abbrev Exterior_Stmt : Prop :=
  ∀ {G I J K : Type} [AddGroup G] (X : Faces G I J K) (deg : G →+ ℤ) (t : G),
    CircleHomology X deg t → Meridian deg t ∧ H2Zero G

abbrev Central_Stmt : Prop :=
  ∀ {G I J K A V : Type} [AddGroup G] [AddCommGroup A] [AddCommGroup V]
    (X : Faces G I J K) (deg : G →+ ℤ) (t : G) (R : Action G A) (U : Action G V)
    (δ : AddMonoid.End V) (n : ℕ) (a : G → A) (B : A →+ A →+ V),
    CircleHomology X deg t → Filtered U δ n → HalfData deg t R U a B →
    ∃! b : G → V, Primitive U (fun g h => B (a g) (R.act g (a h))) t b ∧
      (∀ g h, deg g = 0 → deg h = 0 →
        a (g+h) = a g + a h ∧ b (g+h) = b g + b h + B (a g) (a h)) ∧
      (∀ g, a (t+g-t) = R.act t (a g) ∧ b (t+g-t) = U.act t (b g))

end Frontier.RudolphXChains
