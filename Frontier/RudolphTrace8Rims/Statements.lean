module

public import Frontier.RudolphTrace8Permutation.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8Rims
open Frontier.RudolphTrace8G Frontier.RudolphTrace8Permutation Finset
open scoped Real
variable {ι : Type} [Fintype ι]


def lap (n d k : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ r ∈ range n, kernel n r *
    ((if d ∣ k then (1:ℝ) else 0) - (if d ∣ r+k then (1:ℝ) else 0))

/-- Dart contribution from a stationary cycle, valid for a common period
that need not be the order at this dart. -/
abbrev Lap_Stmt : Prop :=
  ∀ (n d k : ℕ), 0 < n → d ∣ n → k < d → lap n d k = kernel d k / d

abbrev Fixed_Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] (A u : Equiv.Perm ι)
    {Q : Type} [Fintype Q] (rim : Q → Finset ι) (k : Q → ℕ),
    (∀ q, k q < (rim q).card) →
    (∀ q, ∀ x ∈ rim q, u x = (A^(k q)) x) →
    (∀ q, ∀ x ∈ rim q, ∀ i : ℕ, (A^i) x = x ↔ (rim q).card ∣ i) →
    (∀ x, (∃ i : ℕ, u x = (A^i) x) → ∃! q, x ∈ rim q) →
    value A u = ∑ q, Real.cot (π * (k q / ((rim q).card : ℝ)))

end Frontier.RudolphTrace8Rims
end
