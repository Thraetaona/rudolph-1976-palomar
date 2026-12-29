module

public import Frontier.RudolphSmoothEdge.Proofs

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

open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify Frontier.RudolphSmoothPrimitive

namespace Frontier.RudolphSmoothPuiseux

/-- No polynomial, reducedness, or transversality hypothesis. -/
abbrev Section_Stmt : Prop :=
  ∀ (f : E → ℂ) (m : ℕ), AnalyticAt ℂ f 0 → 0 < m →
    analyticOrderAt (fun y => f (0,y)) 0 = m →
    ∃ (n : ℕ) (p : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), f (t^n,p t) = 0

/-- Every principal plane zero set through zero contains a holomorphic arc. -/
abbrev Curve_Stmt : Prop :=
  ∀ f : E → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 → ContainsCurve f

/-- Recognition for the precise link hypothesis of the smooth conjecture. -/
abbrev Algebraic_Stmt : Prop :=
  ∀ k : Loop, Algebraic k →
    ∃ m a y r ts, Normalized m a y r ∧ Tower m a ts ∧ Measured m a [] ts ∧
      Model k (RudolphSmoothDetour.code ts) ∧ (¬ Isotopic k standard → ts ≠ [] ∧ 1 < m)

end Frontier.RudolphSmoothPuiseux
end
