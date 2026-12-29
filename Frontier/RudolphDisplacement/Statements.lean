module

public import Frontier.RudolphContact.Proofs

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
open Polynomial

open Frontier.RudolphContact
namespace Frontier.RudolphDisplacement

def cut (a : ℕ → ℂ) (b : ℕ) (u : ℂ) := ∑ j ∈ Finset.range b, a j * u^j

/-- Exactly the same coefficients through the displacement term,
with arbitrary higher analytic terms. -/
def Through (a : ℕ → ℂ) (t : Stage) (y : ℂ → ℂ) : Prop :=
  ∃ b : ℕ → ℂ, (∀ i ≤ t.β, b i = a i) ∧
    ∀ᶠ u in 𝓝 (0:ℂ), _root_.HasSum (fun i => b i * u^i) (y u)

def raw (m : ℕ) (a : ℕ → ℂ) (t : Stage) (u w : ℂ) :=
  ∏ ζ ∈ roots m, (w - cut a t.β (ζ*u))

abbrev Truncate_Stmt : Prop :=
  ∀ a t, Through a t (cut a (t.β+1)) ∧
    ∀ u, cut a (t.β+1) u = cut a t.β u + a t.β * u^t.β

/-- The exponent includes all copies of every sheet. -/
abbrev Product_Stmt : Prop :=
  ∀ m a t, 0 < m → Contact m a t → ∀ y, Through a t y →
    AnalyticAt ℂ (fun u => raw m a t u (y u)) 0 ∧
    analyticOrderAt (fun u => raw m a t u (y u)) 0 = ↑(t.before * (t.after * t.q))

/-- The center has precisely the stabilizer before the drop. The raw
product has the corresponding multiple order on a transverse disk. -/
abbrev Meridian_Stmt : Prop :=
  ∀ m a t, 0 < m → Contact m a t →
    ∀ᶠ u in 𝓝[≠] (0:ℂ),
      (∀ ζ ∈ roots m, cut a t.β (ζ*u) = cut a t.β u ↔ ζ ∈ roots t.before) ∧
      analyticOrderAt (fun w => raw m a t u (cut a t.β u + w)) 0 = t.before

end Frontier.RudolphDisplacement
end
