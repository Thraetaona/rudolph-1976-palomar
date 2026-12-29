module

public import Frontier.RudolphDisplacement.Proofs
public import Mathlib.Analysis.Complex.OpenMapping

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


open Frontier.RudolphContact Frontier.RudolphDisplacement
namespace Frontier.RudolphSheetProduct

def center (a : ℕ → ℂ) (t : Stage) (v : ℂ) :=
  ∑ i ∈ Finset.range t.β, a i * v^(i/t.before)

def reduced (m : ℕ) (a : ℕ → ℂ) (t : Stage) (v w : ℂ) :=
  ∏ ξ ∈ roots (m/t.before), (w - center a t (ξ*v))

abbrev Reduce_Stmt : Prop :=
  ∀ m a t, 0 < m → Contact m a t →
    (∀ u, center a t (u^t.before) = cut a t.β u) ∧
    (∀ u w, reduced m a t (u^t.before) w ^ t.before = raw m a t u w) ∧
    ∃ F : C(E,ℂ), ∀ v w, F (v^(m/t.before),w) = reduced m a t v w

abbrev Orders_Stmt : Prop :=
  ∀ m a t, 0 < m → Contact m a t →
    (∀ y, Through a t y →
      AnalyticAt ℂ (fun u => reduced m a t (u^t.before) (y u)) 0 ∧
      analyticOrderAt (fun u => reduced m a t (u^t.before) (y u)) 0 = ↑(t.after * t.q)) ∧
    (∀ᶠ u in 𝓝[≠] (0:ℂ),
      AnalyticAt ℂ (fun w => reduced m a t (u^t.before) (cut a t.β u + w)) 0 ∧
      analyticOrderAt (fun w => reduced m a t (u^t.before) (cut a t.β u + w)) 0 = 1)

end Frontier.RudolphSheetProduct
end
