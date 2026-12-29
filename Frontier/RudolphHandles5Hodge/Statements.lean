module

public import Frontier.RudolphHandles5Metric.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1700000

noncomputable section
namespace Frontier.RudolphHandles5Hodge
open Frontier.RudolphXHodge
open scoped Classical
variable {H : Type} [AddCommGroup H] [Module ℝ H]
  {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H}

open Frontier.RudolphHandles5Metric

structure Plane (ω : LinearMap.BilinForm ℝ H) (U : Module.End ℝ H) (L : Submodule ℝ H)
    (s : ∀ x ∈ L, U x ∈ L) (E : (L × L) ≃ₗ[ℝ] H) : Prop where
  realAxis : ∀ x, E (x,0) = x.val
  positive : ∀ x y, (x,y) ≠ 0 → 0 < ω (E (x,y)) (E (y,-x))
  diagonal : ∀ x y, U (E (x,y)) = E (U.restrict s x,U.restrict s y)

abbrev Plane_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H}
    {s : ∀ x ∈ L, U x ∈ L} {K : L →ₗ[ℝ] H}, ω.Nondegenerate →
    (∀ x y, ω x y = -ω y x) → ω.orthogonal L = L →
    Partner ω U L s K → ∃ E : (L × L) ≃ₗ[ℝ] H, Plane ω U L s E

abbrev Hodge_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H} {m : ℕ},
    ω.Nondegenerate → (∀ x y, ω x y = -ω y x) →
    (∀ x y, ω (U x) (U y) = ω x y) → ω.orthogonal L = L →
    (∀ x ∈ L, U x ∈ L) → 0 < m → U^m = 1 →
    ∃ J : H ≃ₗ[ℝ] H, Compatible ω J U ∧ signed J U = 0

end Frontier.RudolphHandles5Hodge
end
