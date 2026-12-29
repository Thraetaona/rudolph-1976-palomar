module

public import Frontier.RudolphFilled.Proofs
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphOuter
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
open Set
noncomputable section

/-- A compact retract of an open subset of the ambient vector space has
finitely generated traversal group. The basepoint is arbitrary. -/
abbrev Retract_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] [CompactSpace X]
    (U : Set E), IsOpen U → ∀ (i : C(X,↥U)) (r : C(↥U,X)),
      (∀ y, r (i y) = y) → ∀ x : X, AddGroup.FG (Travel x)

/-- This is the compact outer piece as a subset of the raw complement. -/
abbrev Outer_Stmt : Prop :=
  ∀ xs k d, HasSum xs k → Disk k d → ∀ e r, Tube d e r → ∀ a : ℝ, 0 < a → a < r →
    let A := {x : ↥(complement d) | x.val ∈ RudolphDiskExterior.outer e a}
    IsPathConnected A ∧ ∀ x : ↥A, AddGroup.FG (Travel x)

end
end Frontier.RudolphOuter
