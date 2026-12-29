module

public import Frontier.RudolphBookNest.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact
namespace Frontier.RudolphNestedLead

def Lead (f : ℂ → ℂ) (ζ : ℂ) (k : ℕ) (c : ℂ) : Prop :=
  Tendsto (fun u : ℂ => (f (ζ*u) - f u) / u^k) (𝓝[≠] 0) (𝓝 c)

abbrev Branch_Stmt : Prop :=
  ∀ p : ℕ, 0 < p → ∀ f, AnalyticAt ℂ f (0:ℂ) → f 0 = 0 →
    ∀ ζ k c, Lead f ζ k c → Lead (fun u => branch p (f u)) ζ k (c/p)

abbrev Lead_Stmt : Prop :=
  ∀ m a ts, Tower m a ts → ∀ ζ : ℂ, ζ^m = 1 → ζ ≠ 1 →
    ∃ k ∈ ts.map Stage.β, First a ζ k ∧ Lead (series a 0 1 ts) ζ k (a k * ζ^k - a k)

end Frontier.RudolphNestedLead
end
