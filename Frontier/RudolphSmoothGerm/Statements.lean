module

public import Frontier.RudolphSmoothReparam.Proofs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic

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
open Frontier.RudolphSmoothPolar Frontier.RudolphSmoothIdentify
open Frontier.RudolphSmoothRound
open Frontier.RudolphSmoothPositive
open Frontier.RudolphSmoothReparam
namespace Frontier.RudolphSmoothGerm


/-- A parametrization in coordinates with the first axis tangent to the
branch. The leading coefficient of the first coordinate can be arbitrary. -/
def param (m : ℕ) (h g : ℂ → ℂ) (u : ℂ) : E :=
  (u^m * h u, u^(m+1) * g u)

/-- Equality of germs of sets and locally injective parametrization. -/
structure Germ (f : E → ℂ) (m : ℕ) (h g : ℂ → ℂ) : Prop where
  positive : 0 < m
  first : AnalyticAt ℂ h 0
  unit : h 0 ≠ 0
  second : AnalyticAt ℂ g 0
  injective : ∃ U ∈ 𝓝 (0 : ℂ), InjOn (param m h g) U
  inside : ∀ᶠ u in 𝓝 (0 : ℂ), f (param m h g u) = 0
  onto : ∀ U ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ x : E, radiusSq x < ε^2 →
    f x = 0 → ∃ u ∈ U, x = param m h g u

abbrev Normalize_Stmt : Prop :=
  ∀ f m h g, Germ f m h g →
    ∃ a y r ε, Normalized m a y r ∧ 0 < ε ∧ Zeros f m y r ε

abbrev Recognize_Stmt : Prop :=
  ∀ k : Loop, ∀ f : E → ℂ, ∀ ε > (0 : ℝ),
    (∀ s ∈ Ioo (0 : ℝ) ε, ∃ l, PositiveLink f s l ∧ Isotopic l k) →
    ∀ m h g, Germ f m h g →
      ∃ a y r ts, Normalized m a y r ∧ Tower m a ts ∧ Measured m a [] ts ∧
        Model k (code ts) ∧ (¬ Isotopic k standard → ts ≠ [] ∧ 1 < m)

end Frontier.RudolphSmoothGerm
end
