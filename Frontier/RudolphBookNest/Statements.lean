module

public import Frontier.RudolphBookBasis.Proofs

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
namespace Frontier.RudolphBookNest

def ratio (a : ℕ → ℂ) (d : ℂ) (t : Stage) := a t.β / d
def gain (a : ℕ → ℂ) (t : Stage) := a t.β / t.p
def branch (p : ℕ) (v : ℂ) := exp (log (1+v)/p)

/-- Every normal chart uses the actual defining function as normal coordinate.
The next shrink therefore compensates for its transverse derivative. -/
def series (a : ℕ → ℂ) : ℕ → ℂ → List Stage → ℂ → ℂ
  | _, _, [], _ => 0
  | j, d, t::ts, u => ratio a d t * u^(t.β-j) *
      branch t.p (series a t.β (gain a t) ts u)

def nest (a : ℕ → ℂ) (ρ : ℝ) : ℕ → ℂ → List Stage → Chart → Chart
  | _, _, [], T => T
  | j, d, t::ts, T => nest a ρ t.β (gain a t) ts
      (cable (resize T (ratio a d t * (ρ:ℂ)^(t.β-j))) t.p t.q)

def model (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) := nest a ρ 0 1 ts initial

abbrev Nest_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    (∀ ρ : ℝ, ∀ z : Circle, model a ρ ts (z,0) = braid m (series a 0 1 ts) ρ z) ∧
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Ready (model a ρ ts) (1/4)

abbrev Analytic_Stmt : Prop :=
  ∀ m a ts, Tower m a ts → AnalyticAt ℂ (series a 0 1 ts) 0 ∧ series a 0 1 ts 0 = 0

end Frontier.RudolphBookNest
end
