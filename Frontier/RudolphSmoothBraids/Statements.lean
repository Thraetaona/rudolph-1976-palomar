module

public import Frontier.RudolphSmoothDetour.Proofs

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
namespace Frontier.RudolphSmoothBraids

/-- The first coordinate records the argument of x, the second coordinate
the actual vertical displacement in the unit round solid torus. -/
def strand (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : E :=
  (Real.sqrt (1 - normSq (f z)) • z^m, f z)

def braid (m : ℕ) (y : ℂ → ℂ) (ρ : ℝ) : Loop := strand m (fun z => y (ρ • z))

/-- The closed parameter disk is inside the convergence ball and inside
the open vertical coordinate chart. No embeddedness premise. -/
def Good (y : ℂ → ℂ) (r ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < r ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → AnalyticAt ℂ y u ∧ ‖y u‖ < 1

def Sheets (m : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ circle1, ∀ w ∈ circle1, z^m = w^m → f z = f w → z = w

abbrev Strand_Stmt : Prop :=
  ∀ m : ℕ, 0 < m → ∀ f : ℂ → ℂ,
    (∀ z ∈ circle1, AnalyticAt ℝ f z ∧ ‖f z‖ < 1) → Sheets m f → Knot (strand m f)

abbrev Sweep_Stmt : Prop :=
  ∀ m : ℕ, 0 < m → ∀ F : ℝ × ℂ → ℂ,
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, AnalyticAt ℝ F (t,z) ∧ ‖F (t,z)‖ < 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, Sheets m (fun z => F (t,z))) →
    Track (strand m (fun z => F (0,z))) (strand m (fun z => F (1,z)))

abbrev Radius_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r →
    (∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good y r ρ) ∧
    (∀ ρ, Good y r ρ → Knot (braid m y ρ)) ∧
    ∀ ρ σ, Good y r ρ → Good y r σ → Track (braid m y ρ) (braid m y σ)

abbrev Equal_Stmt : Prop :=
  ∀ m n a b y w r s ts us, Normalized m a y r → Normalized n b w s →
    Tower m a ts → Tower n b us → code ts = code us →
    ∀ ρ σ, Good y r ρ → Good w s σ → Isotopic (braid m y ρ) (braid n w σ)

abbrev Core_Stmt : Prop :=
  ∀ a y r, Normalized 1 a y r → ∀ ρ, Good y r ρ → Track (braid 1 y ρ) standard

end Frontier.RudolphSmoothBraids
end
