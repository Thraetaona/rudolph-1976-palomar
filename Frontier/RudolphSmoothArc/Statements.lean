module

public import Frontier.RudolphSmoothUnitary.Proofs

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
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify Frontier.RudolphSmoothUnitary
namespace Frontier.RudolphSmoothArc

/-- A single locally embedded analytic arc lying in the zero locus.
No onto, isolated singularity, or tangent assumption. -/
structure Arc (f : E → ℂ) (P : Loop) : Prop where
  analytic : AnalyticAt ℂ P 0
  center : P 0 = 0
  injective : ∃ U ∈ 𝓝 (0:ℂ), InjOn P U
  inside : ∀ᶠ u in 𝓝 (0:ℂ), f (P u) = 0

abbrev Nested_Stmt : Prop :=
  ∀ k l, Knot k → Knot l → k '' circle1 ⊆ l '' circle1 → k '' circle1 = l '' circle1

/-- Full round links consisting of one circle force the onto clause. -/
abbrev Exhaust_Stmt : Prop :=
  ∀ f P, Arc f P → ∀ ε > (0:ℝ),
    (∀ s ∈ Ioo (0:ℝ) ε, ∃ l, PositiveLink f s l) → Parametrizes f P

abbrev Recognize_Stmt : Prop :=
  ∀ k : Loop, ∀ f : E → ℂ, ∀ ε > (0:ℝ),
    (∀ s ∈ Ioo (0:ℝ) ε, ∃ l, PositiveLink f s l ∧ Isotopic l k) →
    ∀ P, Arc f P →
      ∃ m a y r ts, Normalized m a y r ∧ Tower m a ts ∧ Measured m a [] ts ∧
        Model k (code ts) ∧ (¬ Isotopic k standard → ts ≠ [] ∧ 1 < m)

end Frontier.RudolphSmoothArc
end
