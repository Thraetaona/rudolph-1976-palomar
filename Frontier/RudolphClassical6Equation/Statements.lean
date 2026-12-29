module

public import Frontier.RudolphSmoothPuiseux.Proofs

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

namespace Frontier.RudolphClassical6Equation

def Graph (m : ℕ) (y : ℂ → ℂ) (x : E) : Prop :=
  ∃ u : ℂ, x = (u^m,y u)

abbrev Equation_Stmt : Prop :=
  ∀ m : ℕ, 0 < m → ∀ y : ℂ → ℂ, AnalyticAt ℂ y 0 →
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧ ∀ x, g x = 0 ↔ Graph m y x

abbrev Graph_Stmt : Prop :=
  ∀ m : ℕ, 0 < m → ∀ y : ℂ → ℂ, AnalyticAt ℂ y 0 → y 0 = 0 →
    ∀ f : E → ℂ, (∀ᶠ x in 𝓝 (0:E), f x = 0 ↔ Graph m y x) →
    ∃ P, Parametrizes f P

end Frontier.RudolphClassical6Equation
end
