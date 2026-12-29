module

public import Frontier.RudolphPolar7.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3500000
noncomputable section
open Frontier.RudolphCircle Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module
  Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphCohom6Blocks
  Frontier.RudolphCohom6Parts Frontier.RudolphLocal6
open scoped Classical
namespace Frontier.RudolphDiagonal7
variable {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}

def cut (B : Blocks d η) (q : ZerothHomotopy X) : End ℝ (H1 ℝ X) :=
  B.chart.symm.toLinearMap.comp ((LinearMap.single ℝ (fun q => Coh q) q).comp
    ((LinearMap.proj q).comp B.chart.toLinearMap))

def stationary (B : Blocks d η) (v : X ≃ₜ X) (A : End ℝ (H1 ℝ X)) : ℝ :=
  ∑ q ∈ B.finite with next v q = q, LinearMap.trace ℝ _ (cut B q * A)

abbrev Orthogonal_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}
    [FiniteDimensional ℝ (H1 ℝ X)] (B : Blocks d η) (v : X ≃ₜ X),
    let U := pull ℝ (⟨v,v.continuous⟩ : C(X,X))
    Essential d → η.Nondegenerate → (∀ x y, η x y = -η y x) →
    (∀ x y, η (U x) (U y) = η x y) → (∃ m : ℕ, 0 < m ∧ U^m = 1) →
      ∃ J : H1 ℝ X ≃ₗ[ℝ] H1 ℝ X, Compatible η J U ∧
        (∀ q x, J (cut B q x) = cut B q (J x)) ∧
        (∀ q, next v q ≠ q → LinearMap.trace ℝ _ (cut B q * (J.toLinearMap * U)) = 0) ∧
        signed J U = stationary B v (J.toLinearMap * U)

end Frontier.RudolphDiagonal7
end
