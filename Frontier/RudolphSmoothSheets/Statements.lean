module

public import Frontier.RudolphSmoothBranch.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSmoothSheets
noncomputable section
open Frontier.RudolphSmoothBranch Polynomial
open scoped Classical

/-- When u is replaced by ζu, the nth coefficient is multiplied by ζ^n.
These are the actual mth roots giving a first difference at k. -/
def changeAt (m : ℕ) (a : ℕ → ℂ) (k : ℕ) : Finset ℂ :=
  (nthRootsFinset m (1 : ℂ)).filter fun ζ =>
    (∀ n < k, a n * ζ^n = a n) ∧ a k * ζ^k ≠ a k

def Measured (m : ℕ) (a : ℕ → ℂ) (xs : List Stage) : List Stage → Prop
  | [] => True
  | t :: ts =>
    changeAt m a t.β = nthRootsFinset t.before 1 \ nthRootsFinset t.after 1 ∧
    (changeAt m a t.β).card = t.before - t.after ∧
    (∀ z ∈ xs, t.before ∣ (changeAt m a z.β).card) ∧
    t.after * t.q =
      t.β + (xs.map fun z => ((changeAt m a z.β).card / t.before) * z.β).sum ∧
    Measured m a (xs ++ [t]) ts

abbrev Count_Stmt : Prop :=
  ∀ m a ts, 0 < m → (∀ n ≤ m, a n = 0) → Tower m a ts → Measured m a [] ts

abbrev Realized_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∃ ts, Tower m a ts ∧ Measured m a [] ts

end
end Frontier.RudolphSmoothSheets
