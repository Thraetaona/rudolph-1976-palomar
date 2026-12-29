module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphJets6
open Frontier.RudolphEichlerDivisors Module

/-- Linear models of the divisor estimate, without analytic representatives. -/
abbrev Realize_Stmt : Prop :=
  ∀ g m a b : ℕ, 0 < a → (m : ℤ) = (g : ℤ) - 1 + a - b →
    Nonempty (Jets g m a b)

abbrev Empty_Stmt : Prop :=
  ∀ g m : ℕ, Jets g m 0 0 → g ≤ m

end Frontier.RudolphJets6
end
