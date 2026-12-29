module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphResidue

/-- Finitely many shifted generators and finitely many additive residue
characters force every real Laurent-valued equivariant homomorphism to vanish.
No multiplicative relation among the R z is imposed. -/
abbrev Vanish_Stmt : Prop :=
  ∀ {D : Type} [AddGroup D] (p : ℕ) [Fact p.Prime] [Finite (D →+ ZMod p)]
    (R : ℤ → D →+ D) (S : Set D), S.Finite →
    AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤ →
    ∀ f : D →+ LaurentPolynomial ℝ,
      (∀ z x, f (R z x) = LaurentPolynomial.T z * f x) → f = 0

end Frontier.RudolphResidue
