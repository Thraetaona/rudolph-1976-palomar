module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Frontier.RudolphMove7.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module
open scoped RealInnerProductSpace Classical
namespace Frontier.RudolphPolar7
variable {H : Type} [AddCommGroup H] [Module ℝ H]

abbrev Sqrt_Stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : End ℝ E), B.IsSymmetric → (∀ x, x ≠ 0 → 0 < ⟪x, B x⟫) →
    ∃ P : End ℝ E, (∀ x, P (P (B x)) = x) ∧ (∀ x, x ≠ 0 → 0 < ⟪x,P x⟫) ∧
      ∀ L : End ℝ E, (∀ x, B (L x) = L (B x)) → ∀ x, P (L x) = L (P x)

abbrev Polar_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {ω g : LinearMap.BilinForm ℝ H} {U : End ℝ H}, ω.Nondegenerate →
    (∀ x y, ω x y = -ω y x) → (∀ x y, ω (U x) (U y) = ω x y) →
    Invariant U g → ∃ J : H ≃ₗ[ℝ] H, Compatible ω J U ∧
      ∀ L : End ℝ H, (∀ x y, ω (L x) y = ω x (L y)) →
        (∀ x y, g (L x) y = g x (L y)) → ∀ x, J (L x) = L (J x)

end Frontier.RudolphPolar7
end
