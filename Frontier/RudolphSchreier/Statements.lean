module

public import Mathlib.GroupTheory.Schreier

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSchreier
noncomputable section

/-- In a finite-by-infinite-cyclic target, the selected degree-one lift
generates the entire kernel by conjugating a single finite set.
No surjectivity or commutativity is required. -/
abbrev Generate_Stmt : Prop :=
  ∀ {P G : Type} [AddGroup P] [AddGroup.FG P] [AddGroup G]
    (π : P →+ G) (l : G →+ ℤ) [Finite l.ker] (t : P), l (π t) = 1 →
    ∃ S : Set π.ker, S.Finite ∧ AddSubgroup.closure
      {x : π.ker | ∃ s ∈ S, ∃ z : ℤ, x.val = z • t + s.val - z • t} = ⊤

end
end Frontier.RudolphSchreier
