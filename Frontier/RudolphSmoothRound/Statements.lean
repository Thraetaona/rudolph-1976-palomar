module

public import Frontier.RudolphSmoothPolar.Proofs
public import Frontier.RudolphSmoothIdentify.Proofs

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
namespace Frontier.RudolphSmoothRound

def branchMap (m : ℕ) (y : ℂ → ℂ) (u : ℂ) : E := (u^m, y u)

def vertical (m : ℕ) (y : ℂ → ℂ) (ρ : ℝ) (R : ℝ × ℂ → ℝ) (p : ℝ × ℂ) :=
  (ρ^m)⁻¹ • y (R p • p.2)

def round (m : ℕ) (y : ℂ → ℂ) (ρ : ℝ) (R : ℝ × ℂ → ℝ) : Loop :=
  strand m (fun z => vertical m y ρ R (1,z))

def sectionSet (m : ℕ) (y : ℂ → ℂ) (r ρ : ℝ) :=
  {x : E | radiusSq x = (ρ^m)^2 ∧ ∃ u : ℂ, ‖u‖ < r ∧ x = branchMap m y u}

abbrev Sweep_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∀ ρ R, Levels m y r ρ R →
    Knot (round m y ρ R) ∧ Isotopic (round m y ρ R) (braid m y ρ) ∧
      ∀ z ∈ circle1, (ρ^m) • round m y ρ R z = branchMap m y (R (1,z) • z)

abbrev Section_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∀ ρ R, Levels m y r ρ R →
    (fun z => (ρ^m) • round m y ρ R z) '' circle1 = sectionSet m y r ρ

abbrev Model_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r →
    ∃ ts, Tower m a ts ∧ Measured m a [] ts ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ k, Knot k ∧ Model k (code ts) ∧
        (fun z => (ρ^m) • k z) '' circle1 = sectionSet m y r ρ

end Frontier.RudolphSmoothRound
end
