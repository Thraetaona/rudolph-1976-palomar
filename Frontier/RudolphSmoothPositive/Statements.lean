module

public import Frontier.RudolphSmoothRound.Proofs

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
namespace Frontier.RudolphSmoothPositive

/-- A set-theoretic parametrization of the germ. The sign, transversality,
link type and isotopies are not input. -/
def Zeros (f : E → ℂ) (m : ℕ) (y : ℂ → ℂ) (r ε : ℝ) : Prop :=
  ∀ x : E, radiusSq x < ε^2 → (f x = 0 ↔ ∃ u : ℂ, ‖u‖ < r ∧ x = branchMap m y u)

abbrev Radial_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 0 →
    0 < fderiv ℝ (radiusSq ∘ branchMap m y) u u

abbrev Oriented_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r →
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ R, Levels m y r ρ R → ∀ z ∈ circle1,
      0 < fderiv ℝ radiusSq ((ρ^m) • round m y ρ R z) ((-I) • tangent (round m y ρ R) z)

abbrev Links_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∀ f ε, 0 < ε → Zeros f m y r ε →
    ∃ ts, Tower m a ts ∧ Measured m a [] ts ∧
      ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (0 : ℝ) δ,
        ∃ l, PositiveLink f s l ∧ Model l (code ts)

abbrev Algebraic_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∀ f ε, 0 < ε → Zeros f m y r ε →
    f 0 = 0 → fderiv ℂ f 0 = 0 →
    (∀ x, radiusSq x < ε^2 → AnalyticAt ℂ f x ∧ (f x = 0 → x ≠ 0 → fderiv ℂ f x ≠ 0)) →
    ∀ ρ, Good y r ρ → Algebraic (braid m y ρ)

end Frontier.RudolphSmoothPositive
end
