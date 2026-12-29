module

public import Frontier.RudolphCircle.Proofs
public import Frontier.RudolphZZSpace.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphShiftHomology
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSpace
noncomputable section
variable {X : Type} [TopologicalSpace X] {x : X} {deg : Travel x →+ ℤ}
  {Z : FiberBundleCore X X ℤ}

def translation (R : Regular deg Z) : C(Z.TotalSpace,Z.TotalSpace) :=
  ⟨deck Z 1,R.acts _⟩

/-- Surjectivity on integral H₁ and H₂, with explicit chain-level witnesses.
H₁ injectivity is also included. -/
abbrev Shift_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} (t : Path x x), Integral t →
    ∀ (deg : Travel x →+ ℤ), deg (cls t) = 1 →
    ∀ (Z : FiberBundleCore X X ℤ) (R : Regular deg Z),
    (∀ c : C₁ Z.TotalSpace, boundary1 c = 0 →
      ∃ v y, boundary1 v = 0 ∧ push₁ (translation R) v - v = c - boundary2 y) ∧
    (∀ c : C₂ Z.TotalSpace, boundary2 c = 0 →
      ∃ v y, boundary2 v = 0 ∧ push₂ (translation R) v - v = c - boundary3 y) ∧
    (∀ c : C₁ Z.TotalSpace, ∀ y, push₁ (translation R) c - c = boundary2 y →
      ∃ v, boundary2 v = c)

end
end Frontier.RudolphShiftHomology
