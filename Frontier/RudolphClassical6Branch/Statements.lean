module

public import Frontier.RudolphClassical6Projection.Proofs
public import Frontier.RudolphAmbientPatch.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothUnitary Frontier.RudolphSmoothArc

namespace Frontier.RudolphClassical6Branch
open Frontier.RudolphClassical6Projection

/-- A reduced plane curve with isolated singularity at the origin. -/
def Singular (f : E → ℂ) : Prop :=
  f 0 = 0 ∧ fderiv ℂ f 0 = 0 ∧
  ∀ᶠ x in 𝓝 (0:E), AnalyticAt ℂ f x ∧ (f x = 0 → x ≠ 0 → fderiv ℂ f x ≠ 0)

abbrev Prime_Stmt : Prop :=
  ∀ (f : E → ℂ) P, Parametrizes f P → PrimeZero f

abbrev Param_Stmt : Prop :=
  ∀ f : E → ℂ, Singular f → (PrimeZero f ↔ ∃ P, Parametrizes f P)

abbrev Full_Stmt : Prop :=
  ∀ f : E → ℂ, Singular f →
    (PrimeZero f ↔ ∃ ε > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) ε, ∃ l, PositiveLink f r l)

end Frontier.RudolphClassical6Branch
end
