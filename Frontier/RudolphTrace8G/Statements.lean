module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8G
open Complex Finset
open scoped Real ComplexConjugate


def root (n : ℕ) := Complex.exp (2 * π * I / n)
def slope (n i : ℕ) : ℝ := (i % n : ℕ) / (n : ℝ)
def saw (n i : ℕ) : ℝ := if i % n = 0 then 0 else 1 - 2 * slope n i
def kernel (n i : ℕ) := Real.cot (π * (i / (n : ℝ)))
def eval (n : ℕ) (z : ℂ) : ℂ :=
  (∑ r ∈ range n, (kernel n r : ℂ) * (1 - z^r)) / n

abbrev Transform_Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k, eval n (root n ^ k) = -I * (saw n k : ℂ)

abbrev Resolves_Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k : ℕ, k < n →
    (∑ i ∈ range n, (root n ^ k)^i) = if k = 0 then (n : ℂ) else 0

end Frontier.RudolphTrace8G
end
