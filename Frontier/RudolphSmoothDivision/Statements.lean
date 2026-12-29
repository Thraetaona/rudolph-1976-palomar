module

public import Frontier.RudolphSmoothPrimitive.Proofs
public import Mathlib.Analysis.Analytic.Order

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth

namespace Frontier.RudolphSmoothDivision

/-- The quotient extends as a jointly analytic germ, including on the axis. -/
abbrev Division_Stmt : Prop :=
  ∀ f : E → ℂ, AnalyticAt ℂ f 0 →
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : E), f z = f (z.1,0) + z.2 * g z

/-- Finite vertical expansion for a germ of specified vertical order. -/
abbrev Expand_Stmt : Prop :=
  ∀ (f : E → ℂ) (m : ℕ), AnalyticAt ℂ f 0 →
    analyticOrderAt (fun y => f (0,y)) 0 = m →
    ∃ (a : ℕ → ℂ → ℂ) (g : E → ℂ), AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      (∀ i < m, AnalyticAt ℂ (a i) 0 ∧ a i 0 = 0) ∧
      ∀ᶠ z in 𝓝 (0 : E), f z = (∑ i ∈ Finset.range m, a i z.1 * z.2 ^ i) +
        z.2 ^ m * g z

end Frontier.RudolphSmoothDivision
end
