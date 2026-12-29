module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1700000

noncomputable section
namespace Frontier.RudolphHandles5Metric
open Frontier.RudolphXHodge
open scoped Classical
variable {H : Type} [AddCommGroup H] [Module ℝ H]
  {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H}

structure Invariant (U : Module.End ℝ H) (h : LinearMap.BilinForm ℝ H) : Prop where
  symm : ∀ x y, h x y = h y x
  pos : ∀ x, x ≠ 0 → 0 < h x x
  fixed : ∀ x y, h (U x) (U y) = h x y

structure Partner (ω : LinearMap.BilinForm ℝ H) (U : Module.End ℝ H) (L : Submodule ℝ H)
    (s : ∀ x ∈ L, U x ∈ L) (K : L →ₗ[ℝ] H) : Prop where
  iso : ∀ y z, ω (K y) (K z) = 0
  pos : ∀ y : L, y ≠ 0 → 0 < ω (K y) y.val
  commute : ∀ y : L, U (K y) = K (U.restrict s y)

abbrev Average_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {U : Module.End ℝ H} {m : ℕ}, 0 < m → U^m = 1 →
    ∃ h : LinearMap.BilinForm ℝ H, Invariant U h

abbrev Partner_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H}
    {h : LinearMap.BilinForm ℝ H}, ω.Nondegenerate → (∀ x y, ω x y = -ω y x) →
    (∀ x y, ω (U x) (U y) = ω x y) → ω.orthogonal L = L →
    ∀ s : ∀ x ∈ L, U x ∈ L, Invariant U h → ∃ K : L →ₗ[ℝ] H, Partner ω U L s K

end Frontier.RudolphHandles5Metric
end
