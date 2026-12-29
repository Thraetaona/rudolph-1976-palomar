module

public import Frontier.RudolphSmooth.Proofs
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open Set Filter Complex
open scoped ContDiff Manifold Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientPatch

/-- A smooth compact family of inverse function germs with a common inverse. -/
abbrev Inverse_Stmt : Prop :=
  ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
    Module.finrank ℝ X = Module.finrank ℝ Y →
    ∀ {K : Set X} {f : X → Y}, IsCompact K → InjOn f K →
      (∀ x ∈ K, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) ∧ Function.Injective (fderiv ℝ f x)) →
      ∃ e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ (⇑e) = f ∧
        ContDiffOn ℝ ∞ (⇑e) e.source ∧ ContDiffOn ℝ ∞ (⇑e.symm) e.target

/-- Smooth left inverse on the knot, with values in the parameter plane. -/
abbrev Read_Stmt : Prop :=
  ∀ k, Knot k → ∃ r : E → ℂ, ContDiff ℝ ∞ r ∧ ∀ z ∈ circle1, r (k z) = z

/-- Smooth extension of time-dependent data on the knot to ambient space.
It vanishes on a fixed smaller ball, even outside the time interval. -/
abbrev Patch_Stmt : Prop :=
  ∀ k, Knot k → ∀ H : ℝ × ℂ → E, SmoothNear (Icc (0 : ℝ) 1 ×ˢ circle1) H →
    ∃ P : ℝ × E → E, ContDiff ℝ ∞ P ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, P (t,k z) = H (t,z)) ∧
      ∀ t x, radiusSq x ≤ 1/2 → P (t,x) = 0

end Frontier.RudolphAmbientPatch
end
