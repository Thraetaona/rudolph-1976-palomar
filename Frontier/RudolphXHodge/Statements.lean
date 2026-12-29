module

public import Frontier.RudolphReduction.Statements
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Projection

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXHodge
open Frontier.RudolphReduction

variable {H : Type} [AddCommGroup H] [Module ℝ H]

structure Compatible (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H)
    (U : Module.End ℝ H) : Prop where
  square : ∀ x, J (J x) = -x
  positive : ∀ x, x ≠ 0 → 0 < ω x (J x)
  equivariant : ∀ x, U (J x) = J (U x)

noncomputable def signed (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H) :=
  LinearMap.trace ℝ H (J.toLinearMap * U)

abbrev Hodge_Stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (J : V ≃ₗ[ℝ] V) (U : Module.End ℝ V)
    (L : Submodule ℝ V), ω.Nondegenerate → Compatible ω J U →
    ω.orthogonal L = L → (∀ x ∈ L, U x ∈ L) → signed J U = 0

/-- Linear data of the uncut boundary and the map to the capped surface.
Only the restriction of p to the orthogonal of the seam span is used. -/
structure Cutting (X B Y : Type) [AddCommGroup X] [Module ℝ X] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup Y] [Module ℝ Y] (ω : LinearMap.BilinForm ℝ H) (U : Module.End ℝ H) where
  form : LinearMap.BilinForm ℝ B
  pair : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ
  res : X →ₗ[ℝ] B
  conn : B →ₗ[ℝ] Y
  seam : Submodule ℝ B
  turn : B ≃ₗ[ℝ] B
  p : B →ₗ[ℝ] H
  dual : DualSequence form pair res conn
  nd : form.Nondegenerate
  refl : form.IsRefl
  iso : seam ≤ form.orthogonal seam
  motion : ∀ x y, form (turn x) (turn y) = form x y
  invariant : ∀ x, turn x ∈ seam ↔ x ∈ seam
  interior : ∀ x ∈ LinearMap.range res, turn x ∈ LinearMap.range res
  onto : ∀ y, ∃ x ∈ form.orthogonal seam, p x = y
  cap : ∀ x ∈ form.orthogonal seam, ∀ y ∈ form.orthogonal seam, ω (p x) (p y) = form x y
  natural : ∀ x ∈ form.orthogonal seam, U (p x) = p (turn x)

abbrev Signed_Stmt : Prop :=
  ∀ {X B Y V : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (J : V ≃ₗ[ℝ] V) (U : Module.End ℝ V),
    ω.Nondegenerate → Compatible ω J U → Cutting X B Y ω U → signed J U = 0

end Frontier.RudolphXHodge
