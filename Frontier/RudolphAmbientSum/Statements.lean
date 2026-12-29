module

public import Frontier.RudolphAmbientBoost.Proofs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientSum
open Frontier.RudolphAmbientBoost

/-- A negative active arc with a standard complement. -/
def Lower (a : Loop) : Prop :=
  Knot a ∧ (∀ z ∈ circle1, z.im < 0 → (a z).1.im < 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ circle1, -ε < z.im → a z = standard z

abbrev Tangent_Stmt : Prop :=
  ∀ a b : Loop, ∀ z ∈ circle1, DifferentiableAt ℝ a z → DifferentiableAt ℝ b z →
    (∀ᶠ w in 𝓝 z, w ∈ circle1 → a w = b w) → tangent a z = tangent b z

abbrev Position_Stmt : Prop :=
  ∀ a b, Knot a → Knot b → ∃ x y k, Upper x ∧ Lower y ∧ Isotopic a x ∧ Isotopic b y ∧
    Splice x y k

/-- A parenthesization includes arbitrary empty subexpressions. -/
inductive Tree where
  | nil
  | leaf (k : Loop)
  | join (left right : Tree)

def leaves : Tree → List Loop
  | .nil => []
  | .leaf k => [k]
  | .join a b => leaves a ++ leaves b

/-- Every join uses the two oriented hemispheres and specified inactive arcs. -/
def Realized : Tree → Loop → Prop
  | .nil, k => Knot k ∧ Isotopic standard k
  | .leaf a, k => Knot a ∧ Knot k ∧ Isotopic a k
  | .join l r, k => ∃ x y c, Realized l x ∧ Realized r y ∧ Upper x ∧ Lower y ∧
      Splice x y c ∧ Knot k ∧ Isotopic c k

abbrev Trees_Stmt : Prop :=
  ∀ T, (∀ k ∈ leaves T, Knot k) → ∃ k, Realized T k ∧ HasSum (leaves T) k

abbrev Signed_Stmt : Prop :=
  ∀ {n m : ℕ} (K : Fin n → Loop), (∀ i, Knot (K i)) →
    ∀ (idx : Fin m → Fin n) (pos : Fin m → Bool),
      ∃ k, HasSum (List.ofFn (occurrence K idx pos)) k

end Frontier.RudolphAmbientSum
end
