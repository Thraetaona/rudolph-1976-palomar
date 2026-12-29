module

public import Frontier.RudolphNestedLead.Proofs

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

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour
namespace Frontier.RudolphNestedLink

def binding (m : ℕ) (a : ℕ → ℂ) (ts : List Stage) (ρ : ℝ) :=
  braid m (series a 0 1 ts) ρ

abbrev Track_Stmt : Prop :=
  ∀ m a y r ts, Normalized m a y r → Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Track (braid m y ρ) (binding m a ts ρ) ∧ Knot (binding m a ts ρ)

/-- Use exactly the same measured germ, code and radius for both realizations. -/
def Realized {k : Loop} (R : Representative k) (ρ : ℝ) : Prop :=
  let L := binding R.m R.a R.ts ρ
  let T := model R.a ρ R.ts
  Installed R.m R.a ρ k R.ts standard ∧
    Knot L ∧ Isotopic k L ∧ Knot (inverse L) ∧ Isotopic (inverse k) (inverse L) ∧
    (∀ z : Circle, T (z,0) = L z) ∧ Ready T (1/4)

abbrev Link_Stmt : Prop :=
  ∀ k (R : Representative k), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Realized R ρ

end Frontier.RudolphNestedLink
end
