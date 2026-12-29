module

public import Frontier.RudolphZZCochainLaurent.Proofs
public import Mathlib.Data.Real.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLaurentDual

/-- A finite Laurent module with no nonzero Laurent-valued functional
is finite-dimensional over the coefficient field. -/
abbrev Finite_Stmt : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℝ M] [Module (LaurentPolynomial ℝ) M]
    [IsScalarTower ℝ (LaurentPolynomial ℝ) M] [Module.Finite (LaurentPolynomial ℝ) M],
    (∀ f : M →ₗ[LaurentPolynomial ℝ] LaurentPolynomial ℝ, f = 0) → Module.Finite ℝ M

end Frontier.RudolphLaurentDual
