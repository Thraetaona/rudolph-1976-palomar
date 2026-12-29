module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps

variable {K A C : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup C]

/-- In the one-prime cover, C here denotes the central space modulo the
seam line. The displacement may depend arbitrarily on the first coordinate. -/
def centers (T : A →ₗ[K] A) (a : A) (f : A → C) (x : A × C) : A × C :=
  (T x.1 + a, x.2 + f x.1)

abbrev Fixed {X : Type} (u : X → X) := {x : X // u x = x}

abbrev Centers_Stmt : Prop :=
  ∀ {k E W : Type} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup W] [Module k W]
    (T : E →ₗ[k] E) (a : E) (f : E → W) (s : ℕ),
    (s : k) ≠ 0 → (∀ x, (centers T a f)^[s] x = x) →
    (∀ x, T x + a = x → f x = 0) ∧
    Nonempty (Fixed (centers T a f) ≃ (Fixed T × W)) ∧
    Nat.card (Fixed (centers T a f)) = Nat.card (Fixed T) * Nat.card W

end Frontier.RudolphCaps
