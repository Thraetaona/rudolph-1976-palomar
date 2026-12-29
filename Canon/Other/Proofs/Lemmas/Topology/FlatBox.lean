module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000


/-!
# Boxes and flat boxes

Open sets of a space that are convex sets in coordinates, and open sets meeting a given subset in
the product of a box with a coordinate point: the neighbourhoods that local flatness provides for
a submanifold of codimension two.
-/

open Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A subset is a convex piece when it is homeomorphic to a convex set of some `ℝⁿ`. -/
def IsConvexPiece (A : Set X) : Prop :=
  ∃ (n : ℕ) (C : Set (Fin n → ℝ)), Convex ℝ C ∧ Nonempty (A ≃ₜ C)

/-- Every point has arbitrarily small open neighbourhoods that are convex pieces. -/
def HasConvexNhds (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConvexPiece V

/-- An open set is a flat box for `D` when, in coordinates making it a product of intervals, `D`
is cut out by the vanishing of two coordinates whose intervals are neighbourhoods of zero. -/
def IsFlatBox (D V : Set X) : Prop :=
  IsOpen V ∧ ∃ (n : ℕ) (J : Fin n → Set ℝ) (a b : Fin n) (e : V ≃ₜ Set.univ.pi J),
    a ≠ b ∧ (∀ i, Convex ℝ (J i)) ∧ J a ∈ 𝓝 0 ∧ J b ∈ 𝓝 0 ∧
      ∀ y : V, (y : X) ∈ D ↔ (e y : Fin n → ℝ) a = 0 ∧ (e y : Fin n → ℝ) b = 0

/-- Every point of `D` has arbitrarily small flat boxes. -/
def HasFlatBoxes (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, x ∈ V ∧ IsFlatBox D V

/-- A flat box is a convex piece. -/
lemma IsFlatBox.isConvexPiece {D V : Set X} (h : IsFlatBox D V) : IsConvexPiece V := by
  obtain ⟨-, n, J, -, -, e, -, hJ, -⟩ := h
  exact ⟨n, _, convex_pi fun i _ ↦ hJ i, ⟨e⟩⟩

end Canon

-- MODIFIED FOR THE RUDOLPH FORMALIZATION. This file was ported from Quantum topology in Lean
-- to Lean 4.34.1 and the pinned Mathlib. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
