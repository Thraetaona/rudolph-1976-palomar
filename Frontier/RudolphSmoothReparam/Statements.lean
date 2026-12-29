module

public import Frontier.RudolphSmoothPositive.Proofs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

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
namespace Frontier.RudolphSmoothReparam


def wheel (x : ℝ) := (Circle.exp x : ℂ)

/-- Increasing one-turn change of angular coordinate. -/
structure Lift (k l : Loop) (v : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  positive : ∀ x, 0 < deriv v x
  shift : ∀ x, v (x + 2*Real.pi) = v x + 2*Real.pi
  equation : ∀ x, k (wheel x) = l (wheel (v x))

abbrev Lift_Stmt : Prop :=
  ∀ f s k l, 0 < s → PositiveLink f s k → PositiveLink f s l → ∃ v, Lift k l v

abbrev Track_Stmt : Prop :=
  ∀ f s k l, 0 < s → PositiveLink f s k → PositiveLink f s l → Track k l

abbrev Recognize_Stmt : Prop :=
  ∀ k : Loop, ∀ f : E → ℂ, ∀ ε > (0 : ℝ),
    (∀ s ∈ Ioo (0 : ℝ) ε, ∃ l, PositiveLink f s l ∧ Isotopic l k) →
    ∀ m a y r, Normalized m a y r → ∀ δ > (0 : ℝ), Zeros f m y r δ →
      ∃ ts, Tower m a ts ∧ Measured m a [] ts ∧ Model k (code ts) ∧
        (¬ Isotopic k standard → ts ≠ [] ∧ 1 < m)

end Frontier.RudolphSmoothReparam
end
