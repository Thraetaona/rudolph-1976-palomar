module

public import Frontier.RudolphClassical7Null.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
open Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Null
namespace Frontier.RudolphClassical7Stable

/-- Finite additions of knots individually known to admit a smooth proper disk. -/
inductive Stack : Orbits → Prop
  | nil : Stack 0
  | cons {x y} : Slice x → Stack y → Stack (x+y)

/-- Stable equality allows finite sums of slice knots on either side. -/
def Stable (x y : Orbits) := ∃ u v, Stack u ∧ Stack v ∧ x + u = y + v

abbrev Stable_Stmt : Prop := Equivalence Stable ∧
  (∀ {x y u v}, Stable x y → Stable u v → Stable (x+u) (y+v)) ∧
  (∀ {x y}, Stable x y → Stable (back x) (back y))

abbrev Detect_Stmt : Prop :=
  (∀ {x}, Slice x → Stable x 0) ∧
    (Delete ↔ ∀ x, Stable x 0 → Slice x)

abbrev Word_Stmt : Prop :=
  ∀ {a b}, Knot a → Knot b → (Stable (cls a) (cls b) ↔ ∃ (l r : List Loop) (x y : Loop),
    (∀ k ∈ l, Knot k ∧ ∃ d, Disk k d) ∧ (∀ k ∈ r, Knot k ∧ ∃ d, Disk k d) ∧
    Frontier.RudolphSmooth.HasSum (a :: l) x ∧ Frontier.RudolphSmooth.HasSum (b :: r) y ∧
    Ambient x y)

end Frontier.RudolphClassical7Stable
end

