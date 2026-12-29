module

public import Frontier.RudolphFour.Proofs
public import Frontier.RudolphFilled.Proofs
public import Frontier.RudolphMeridian.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphThree
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphSmall Frontier.RudolphShiftHomology Frontier.RudolphFour Frontier.RudolphMayer Frontier.RudolphMeridian Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphProduct FreeAddCommGroup
open scoped unitInterval
noncomputable section

abbrev Open_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ThirdZero X → ThirdZero ↥(U ∩ V) → ThirdZero U

abbrev Exterior_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r : ℝ}, Tube d e r →
    ThirdZero ↥(complement d) ∧ ∀ a, 0 < a → a < r → ThirdZero ↥(K d e a)

abbrev Cyclic_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X], ThirdZero X → ∀ {x : X} {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore X X ℤ} (R : RudolphSpace.Regular deg Z) (c : C₂ Z.TotalSpace) y,
    push₂ (translation R) c - c = boundary3 y → ∃ v, boundary3 v = c

end
end Frontier.RudolphThree
