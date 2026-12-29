module

public import Frontier.RudolphSmoothBraids.Proofs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
open Frontier.RudolphSmoothBraids
namespace Frontier.RudolphSmoothPolar

/-- Real level of the branch (u^m,y(u)) at u = s z. The t=0 level is
cylindrical, and the t=1 level is round. -/
def level (m : ℕ) (y : ℂ → ℂ) (t s : ℝ) (z : ℂ) : ℝ :=
  (s^m)^2 + t^2 * normSq (y (s • z))

structure Levels (m : ℕ) (y : ℂ → ℂ) (r ρ : ℝ) (R : ℝ × ℂ → ℝ) : Prop where
  good : Good y r ρ
  thin : ∀ u : ℂ, ‖u‖ ≤ ρ → ‖y u‖ < ρ^m
  analytic : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, AnalyticAt ℝ R (t,z)
  positive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, 0 < R (t,z)
  upper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, R (t,z) ≤ ρ
  exact : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, ∀ s : ℝ, 0 < s →
    (level m y t s z = (ρ^m)^2 ↔ s = R (t,z))

abbrev Tail_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    g 0 = a (m+1) ∧ ∀ u : ℂ, y u = u^(m+1) * g u

abbrev Polar_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r →
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ R, Levels m y r ρ R

end Frontier.RudolphSmoothPolar
end
