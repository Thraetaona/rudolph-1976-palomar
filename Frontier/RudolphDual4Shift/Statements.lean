module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDual4Shift

/-- A simultaneous linear choice for all edge assignments. On every
sequence bounded below in support it agrees with evaluation at zero.
On arbitrary input it kills the sufficiently far negative translates. -/
def Projects {k : Type} [Field k] (P : (ℤ → k) →ₗ[k] k) : Prop :=
  (∀ v, BddBelow (Function.support v) → P v = v 0) ∧
  ∀ v : ℤ → k, ∃ b : ℤ, ∀ m < b, P (fun i => v (i + m)) = 0

abbrev Project_Stmt : Prop :=
  ∀ (k : Type) [Field k], ∃ P : (ℤ → k) →ₗ[k] k, Projects P

end Frontier.RudolphDual4Shift
