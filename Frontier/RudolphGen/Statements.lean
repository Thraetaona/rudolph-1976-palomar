module

public import Frontier.RudolphZZZTransport.Statements
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphGen
open Frontier.RudolphLift Frontier.RudolphTransport
noncomputable section

/-- Include every translate, with both positive and negative exponents. -/
def tests {P : Type} [AddGroup P] (deg : P →+ ℤ) (t : P)
    {n : ℕ} (a : Fin n → deg.ker) : Set deg.ker :=
  {g | ∃ i : Fin n, ∃ z : ℤ, rotate deg (z • t) (a i) = g}

/-- Before any abelianization the translates generate the kernel. -/
abbrev Generate_Stmt : Prop :=
  ∀ {P : Type} [AddGroup P] [AddGroup.FG P] (deg : P →+ ℤ) (t : P),
    Meridian deg t → ∃ n : ℕ, ∃ a : Fin n → deg.ker,
      AddSubgroup.closure (tests deg t a) = ⊤

abbrev Separate_Stmt : Prop :=
  ∀ {P : Type} [AddGroup P] [AddGroup.FG P] (deg : P →+ ℤ) (t : P),
    Meridian deg t → ∃ n : ℕ, ∃ a : Fin n → deg.ker,
      ∀ {W : Type} [AddCommGroup W] (χ : deg.ker →+ W),
        (∀ i : Fin n, ∀ z : ℤ, χ (rotate deg (z • t) (a i)) = 0) → ∀ g, χ g = 0

abbrev Invariant_Stmt : Prop :=
  ∀ {P : Type} [AddGroup P] (deg : P →+ ℤ) (t : P), Meridian deg t →
    ∀ {W : Type} [AddCommGroup W] (χ : deg.ker →+ W),
      (∀ g, χ (rotate deg t g) = χ g) → ∀ g, χ g = 0

end
end Frontier.RudolphGen
