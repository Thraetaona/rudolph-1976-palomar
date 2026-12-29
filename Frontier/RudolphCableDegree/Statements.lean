module

public import Frontier.RudolphSheetProduct.Proofs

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

open Frontier.RudolphContact Frontier.RudolphDisplacement Frontier.RudolphSheetProduct
open Frontier.RudolphSmoothBraids
namespace Frontier.RudolphCableDegree

/-- Dividing by z^n gives a unit extending over the whole closed disk.
The positive orientation is increasing argument in the complex plane. -/
def Winds (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g disk2 ∧ (∀ z ∈ disk2, g z ≠ 0) ∧
    ∀ z ∈ circle1, f z = z^n * g z

abbrev Winding_Stmt : Prop :=
  ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → ∀ n : ℕ, analyticOrderAt f 0 = n →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (fun z => f (r • z)) n

def cable (a : ℕ → ℂ) (t : Stage) (v : ℂ) :=
  center a t (v^t.p) + a t.β * v^(t.β/t.after)

/-- Native parameter v = u^d. There is no repeated traversal remaining. -/
abbrev Native_Stmt : Prop :=
  ∀ m a t, 0 < m → Contact m a t → t.after ∣ t.β →
    (∀ u, cable a t (u^t.after) = cut a (t.β+1) u) ∧
    analyticOrderAt (fun v => reduced m a t (v^t.p) (cable a t v)) 0 = ↑t.q ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Winds (fun z => reduced m a t ((r • z)^t.p) (cable a t (r • z))) t.q

abbrev Tower_Stmt : Prop :=
  ∀ m a ts, 0 < m → (∀ n ≤ m, a n = 0) → Tower m a ts →
    ∀ t ∈ ts, Contact m a t ∧ t.after = t.before.gcd t.β ∧ 0 < t.β ∧ 2 ≤ t.p ∧ t.p.Coprime t.q

end Frontier.RudolphCableDegree
end
