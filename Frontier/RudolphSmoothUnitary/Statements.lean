module

public import Frontier.RudolphSmoothGerm.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify Frontier.RudolphSmoothGerm
namespace Frontier.RudolphSmoothUnitary

/-- A holomorphic parametrization in the original coordinates. Its leading
order and leading direction are unrestricted. -/
structure Parametrizes (f : E → ℂ) (P : Loop) : Prop where
  analytic : AnalyticAt ℂ P 0
  center : P 0 = 0
  injective : ∃ U ∈ 𝓝 (0:ℂ), InjOn P U
  inside : ∀ᶠ u in 𝓝 (0:ℂ), f (P u) = 0
  onto : ∀ U ∈ 𝓝 (0:ℂ), ∃ ε > (0:ℝ), ∀ x, radiusSq x < ε^2 →
    f x = 0 → ∃ u ∈ U, x = P u

def Rotation (U : E ≃L[ℂ] E) : Prop :=
  (∀ x, radiusSq (U x) = radiusSq x) ∧
    (∀ k, Knot k → Track k (U ∘ k)) ∧
    ∀ f s k, PositiveLink f s k → PositiveLink (f ∘ U.symm) s (U ∘ k)

abbrev Rotate_Stmt : Prop :=
  ∀ v : E, v ≠ 0 → ∃ U, Rotation U ∧ (U v).2 = 0 ∧ (U v).1 ≠ 0

abbrev Align_Stmt : Prop :=
  ∀ f P, Parametrizes f P → ∃ U m h g, Rotation U ∧
    Germ (f ∘ U.symm) m h g ∧ ∀ᶠ z in 𝓝 (0:ℂ), U (P z) = param m h g z

abbrev Recognize_Stmt : Prop :=
  ∀ k : Loop, ∀ f : E → ℂ, ∀ ε > (0:ℝ),
    (∀ s ∈ Ioo (0:ℝ) ε, ∃ l, PositiveLink f s l ∧ Isotopic l k) →
    ∀ P, Parametrizes f P →
      ∃ m a y r ts, Normalized m a y r ∧ Tower m a ts ∧ Measured m a [] ts ∧
        Model k (code ts) ∧ (¬ Isotopic k standard → ts ≠ [] ∧ 1 < m)

end Frontier.RudolphSmoothUnitary
end
