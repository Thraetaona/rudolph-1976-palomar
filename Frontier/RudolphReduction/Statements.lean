module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphReduction

variable {k X V Y : Type} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]

/-- The pullback to boundary cohomology of the reduced subspace inside Jᗮ/J. -/
def reduced (ω : LinearMap.BilinForm k V) (L J : Submodule k V) : Submodule k V :=
  J ⊔ (L ⊓ ω.orthogonal J)

/-- X = H¹ of the cyclic interior, V = H¹ of its *whole* boundary,
Y = relative H².  The sign of the connecting map can be absorbed in P. -/
structure DualSequence (ω : LinearMap.BilinForm k V) (P : X →ₗ[k] Y →ₗ[k] k)
    (i : X →ₗ[k] V) (d : V →ₗ[k] Y) : Prop where
  exactAt : LinearMap.range i = LinearMap.ker d
  separated : ∀ y, (∀ x, P x y = 0) → y = 0
  adjoint : ∀ x v, ω (i x) v = P x (d v)

abbrev Boundary_Stmt : Prop :=
  ∀ {F E B R : Type} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup B] [Module F B] [AddCommGroup R] [Module F R]
    (ω : LinearMap.BilinForm F B) (P : E →ₗ[F] R →ₗ[F] F)
    (i : E →ₗ[F] B) (d : B →ₗ[F] R), DualSequence ω P i d →
    ω.orthogonal (LinearMap.range i) = LinearMap.range i

/-- Self-annihilation of the pullback is equivalent to self-annihilation in
the quotient. The interval bounds and stability are part of the result. -/
abbrev Cut_Stmt : Prop :=
  ∀ {F B : Type} [Field F] [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    (ω : LinearMap.BilinForm F B) (L J : Submodule F B) (U : B ≃ₗ[F] B),
    ω.Nondegenerate → ω.IsRefl → ω.orthogonal L = L → J ≤ ω.orthogonal J →
    (∀ x y, ω (U x) (U y) = ω x y) → (∀ x, U x ∈ J ↔ x ∈ J) →
    (∀ x ∈ L, U x ∈ L) →
    J ≤ reduced ω L J ∧ reduced ω L J ≤ ω.orthogonal J ∧
    ω.orthogonal (reduced ω L J) = reduced ω L J ∧
    ∀ x ∈ reduced ω L J, U x ∈ reduced ω L J

end Frontier.RudolphReduction
