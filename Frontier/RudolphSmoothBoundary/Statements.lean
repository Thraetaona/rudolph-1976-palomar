module

public import Frontier.RudolphSmooth.Proofs
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Complex
open scoped ContDiff ComplexConjugate
noncomputable section

namespace Frontier.RudolphSmoothBoundary
open Frontier.RudolphSmooth

/-- The knot complement within the boundary sphere of the ball.
This is the unfilled boundary portion of the disk complement. -/
def rim (d : Loop) : Set ↥(complement d) := {x | x.val ∈ sphere3}

abbrev KnotComplement_Stmt : Prop :=
  ∀ k, Knot k → IsPathConnected (sphere3 \ k '' circle1)

abbrev Rim_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d → IsPathConnected (rim d)

/-- Every connected component (for paths) of the full inverse image of
the sphere portion meets the sheets over every point of that portion. -/
abbrev Sheets_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : Y → X),
    IsCoveringMap f → ∀ U : Set X, IsPathConnected U →
    ∀ x ∈ U, ∀ y ∈ f ⁻¹' U, ∃ z, f z = x ∧ JoinedIn (f ⁻¹' U) y z

/-- A loop in the sphere portion shifts all the sheets over its base point.
The conclusion concerns the full inverse image even for infinitely many
sheets. No generation assumption on the disk group. -/
abbrev CyclicRim_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ {Y : Type} [TopologicalSpace Y] (f : Y → ↥(complement d)), IsCoveringMap f →
    ∀ x ∈ rim d, ∀ (p : Path x x), (∀ t, p t ∈ rim d) →
    ∀ s : ℤ → Y, (∀ y, f y = x ↔ ∃ j, s j = y) →
    (∀ j, ∃ q : Path (s j) (s (j+1)), ∀ t, f (q t) = p t) →
    IsPathConnected (f ⁻¹' rim d)

end Frontier.RudolphSmoothBoundary
end
