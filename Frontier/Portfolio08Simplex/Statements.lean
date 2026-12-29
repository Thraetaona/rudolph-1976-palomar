module

public import Frontier.Portfolio08Obstruction.Proofs
public import Frontier.Portfolio08Cayley.Proofs
public import Frontier.RudolphFilled.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Simplex
open Canon Finsupp Frontier.Portfolio07Link Frontier.RudolphSingular

abbrev Cn (X : Type) [TopologicalSpace X] (n : ℕ) := TwistedChains X ℤ n

/-- Every integral two-cycle bounds. The image of the triangle boundary
is saturated in the edge group. Both clauses concern *all* singular chains. -/
def Base (X : Type) [TopologicalSpace X] : Prop :=
  (∀ c : Cn X 2, (D X).boundary 1 c = 0 → ∃ w, (D X).boundary 2 w = c) ∧
  (∀ c : Cn X 1, ∀ (n : ℤ), n ≠ 0 → (∃ w, (D X).boundary 1 w = n • c) →
    ∃ w, (D X).boundary 1 w = c)

abbrev Simplex_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] {x : X} (t : Path x x), Integral t →
    Base X ∧ ∀ c : Cn X 1, (D X).boundary 0 c = 0 →
      ∃! n : ℤ, ∃ w, (D X).boundary 1 w = c - n • single (Hurewicz.pathSimplex t) 1

end Frontier.Portfolio08Simplex
