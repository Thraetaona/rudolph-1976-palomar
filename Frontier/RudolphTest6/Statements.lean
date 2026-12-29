module

public import Frontier.RudolphAtlas6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphTest6
open Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Module Finset
open Frontier.RudolphXHodge
open scoped Classical
variable {H : Type} [AddCommGroup H] [Module ℝ H]

/-- Paired real periods. No star, basis, complex structure or trace is an input.
The two maps can be evaluated in the actual symplectic quotient. -/
structure Tests {h : ℕ} (C : Fin h → Curve) (ω : LinearMap.BilinForm ℝ H) (U : End ℝ H) where
  m : ℕ
  X : (BasisIndex C m → ℝ) →ₗ[ℝ] H
  Y : (BasisIndex C m → ℝ) →ₗ[ℝ] H
  size : finrank ℝ H ≤ Fintype.card (BasisIndex C m)
  positive : ∀ v, v ≠ 0 → 0 < ω (X v) (Y v)
  left : ∀ a, Y (Pi.basisFun ℝ _ (.inl (a,false))) = X (Pi.basisFun ℝ _ (.inl (a,true)))
  right : ∀ a, Y (Pi.basisFun ℝ _ (.inl (a,true))) = -X (Pi.basisFun ℝ _ (.inl (a,false)))
  realPart : ∀ a, U (X (Pi.basisFun ℝ _ (.inl (a,false)))) =
    (eigen C a).re • X (Pi.basisFun ℝ _ (.inl (a,false))) -
    (eigen C a).im • X (Pi.basisFun ℝ _ (.inl (a,true)))
  imagPart : ∀ a, U (X (Pi.basisFun ℝ _ (.inl (a,true)))) =
    (eigen C a).im • X (Pi.basisFun ℝ _ (.inl (a,false))) +
    (eigen C a).re • X (Pi.basisFun ℝ _ (.inl (a,true)))
  off : ∀ i, ∃ (v : Fin m → ℝ), v i = 0 ∧
    U (Y (Pi.basisFun ℝ _ (.inr i))) = ∑ j, v j • X (Pi.basisFun ℝ _ (.inr j)) ∧
    -U (X (Pi.basisFun ℝ _ (.inr i))) = ∑ j, v j • Y (Pi.basisFun ℝ _ (.inr j))

abbrev Project_Stmt : Prop :=
  ∀ {H V : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ H} {J : H ≃ₗ[ℝ] H} {U : End ℝ H}, Compatible ω J U →
    (∀ a b, ω a b = -ω b a) →
    ∀ X Y : V →ₗ[ℝ] H, (∀ v, v ≠ 0 → 0 < ω (X v) (Y v)) →
      Function.Injective (X - J.toLinearMap.comp Y : V →ₗ[ℝ] H)

abbrev Action_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {ω : LinearMap.BilinForm ℝ H} {J : H ≃ₗ[ℝ] H} {U : End ℝ H}
    {h : ℕ} {C : Fin h → Curve}, Compatible ω J U →
    (∀ a b, ω a b = -ω b a) → Tests C ω U → Nonempty (Action C J U)

end Frontier.RudolphTest6
end
