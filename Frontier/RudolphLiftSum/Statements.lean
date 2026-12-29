module

public import Frontier.RudolphSweep.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLiftSum
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphFour Frontier.RudolphStokes Frontier.RudolphShiftHomology Frontier.RudolphSpace Frontier.RudolphHeightBoundary Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageH1 Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphOriented Frontier.RudolphSweep FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}

structure Principal (p : C(Y,X)) (T : G → C(Y,Y)) : Prop where
  cover : IsCoveringMap p
  onto : Function.Surjective p
  above : ∀ g y, p (T g y) = p y
  orbit : ∀ y z, p y = p z → ∃ g, T g y = z
  mul : ∀ g a y, T g (T a y) = T (g+a) y

def norm {B : Type} [TopologicalSpace B] (T : G → C(Y,Y)) :
    FreeAddCommGroup C(B,Y) →+ FreeAddCommGroup C(B,Y) :=
  ∑ᶠ g, FreeAddCommGroup.map (fun a => (T g).comp a)

structure Lifts (p : C(Y,X)) (T : G → C(Y,Y)) where
  edge : C₁ X →+ C₁ Y
  tri : C₂ X →+ C₂ Y
  tet : C₃ X →+ C₃ Y
  four : C₄ X →+ C₄ Y
  e : ∀ c, edge (push₁ p c) = norm T c
  a : ∀ c, tri (push₂ p c) = norm T c
  b : ∀ c, tet (push₃ p c) = norm T c
  d : ∀ c, four (push₄ p c) = norm T c
  one : ∀ c, boundary2 (tri c) = edge (boundary2 c)
  two : ∀ c, boundary3 (tet c) = tri (boundary3 c)
  three : ∀ c, boundary4 (four c) = tet (boundary4 c)

abbrev Lift_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → Nonempty (Lifts p T)

abbrev Equivariant_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → ∀ L : Lifts p T,
    ∀ (g : X ≃ₜ X) (f : Y ≃ₜ Y) (β : Equiv.Perm G),
      (∀ y, p (f y) = g (p y)) → (∀ a y, f (T a y) = T (β a) (f y)) →
      ∀ c, preserves g c → preserves f (L.tri c)

abbrev Support_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T → ∀ L : Lifts p T,
      ∀ (H : X → ℝ) (c : C₃ X), c ∈ away H → L.tet c ∈ away (H ∘ p)

end
end Frontier.RudolphLiftSum
