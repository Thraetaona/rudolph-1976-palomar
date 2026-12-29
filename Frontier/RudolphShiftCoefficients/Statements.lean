module

public import Frontier.RudolphShiftHomology.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphShiftCoefficients
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSpace
  Frontier.RudolphShiftHomology
noncomputable section

/-- No invariant class in either positive degree through two, with arbitrary
constant abelian coefficients. Cochains are additive maps on integral chains.
Invariance is only required modulo a coboundary. -/
abbrev Coefficients_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X} (t : Path x x), Integral t →
    ∀ (deg : Travel x →+ ℤ), deg (cls t) = 1 →
    ∀ (Z : FiberBundleCore X X ℤ) (R : Regular deg Z) (A : Type) [AddCommGroup A],
    (∀ (f : C₁ Z.TotalSpace →+ A) (q : C₀ Z.TotalSpace →+ A),
      (∀ y, f (boundary2 y) = 0) →
      (∀ c, f (push₁ (translation R) c) - f c = q (boundary1 c)) →
      ∃ g : C₀ Z.TotalSpace →+ A, ∀ c, f c = g (boundary1 c)) ∧
    (∀ (f : C₂ Z.TotalSpace →+ A) (q : C₁ Z.TotalSpace →+ A),
      (∀ y, f (boundary3 y) = 0) →
      (∀ c, f (push₂ (translation R) c) - f c = q (boundary2 c)) →
      ∃ g : C₁ Z.TotalSpace →+ A, ∀ c, f c = g (boundary2 c))

end
end Frontier.RudolphShiftCoefficients
