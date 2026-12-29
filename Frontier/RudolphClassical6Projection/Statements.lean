module

public import Frontier.RudolphClassical6Equation.Proofs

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

namespace Frontier.RudolphClassical6Projection
open Frontier.RudolphClassical6Equation

def Projection (n : ℕ) (f : E → ℂ) (x : E) : Prop :=
  ∃ u : ℂ, u^n = x.1 ∧ f (u,x.2) = 0

/-- The local vanishing ideal of the analytic zero set is prime.
The separate condition f(0)=0 makes its vanishing ideal proper. -/
def PrimeZero (f : E → ℂ) : Prop :=
  ∀ g h : E → ℂ, AnalyticAt ℂ g 0 → AnalyticAt ℂ h 0 →
    (∀ᶠ x in 𝓝 (0:E), f x = 0 → g x * h x = 0) →
      (∀ᶠ x in 𝓝 (0:E), f x = 0 → g x = 0) ∨
      (∀ᶠ x in 𝓝 (0:E), f x = 0 → h x = 0)

def Resolved (A : E → Prop) : Prop :=
  (∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 (0:E), g x = 0 ↔ A x) ∧
  ∀ f : E → ℂ, f 0 = 0 → PrimeZero f → (∀ᶠ x in 𝓝 (0:E), f x = 0 ↔ A x) →
    ∃ P, Parametrizes f P

abbrev Factor_Stmt : Prop :=
  ∀ f : E → ℂ, AnalyticAt ℂ f 0 → ∀ m : ℕ,
    analyticOrderAt (fun y => f (0,y)) 0 = ↑(m+1 : ℕ) →
      ∃ (n : ℕ) (y : ℂ → ℂ) (g : E → ℂ),
        0 < n ∧ AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ AnalyticAt ℂ g 0 ∧
        analyticOrderAt (fun u => g (0,u)) 0 = m ∧
        ∀ᶠ z in 𝓝 (0:E), f (z.1^n,z.2) = (z.2-y z.1) * g z

abbrev Projection_Stmt : Prop :=
  ∀ (m : ℕ) (f : E → ℂ), AnalyticAt ℂ f 0 →
    analyticOrderAt (fun y => f (0,y)) 0 = m → ∀ n : ℕ, 0 < n →
      Resolved (Projection n f)

end Frontier.RudolphClassical6Projection
end
