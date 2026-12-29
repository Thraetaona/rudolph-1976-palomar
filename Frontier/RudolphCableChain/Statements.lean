module

public import Frontier.RudolphCableTube.Proofs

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
open Frontier.RudolphCableDegree Frontier.RudolphSmoothBraids
open Frontier.RudolphLongitude
open Frontier.RudolphCableTube Frontier.RudolphSmoothDetour Frontier.RudolphSmoothProfile
namespace Frontier.RudolphCableChain

/-- A genuine chain of oriented smooth knots. Each transition carries the exact
solid tube and framing from Cabling, joined by isotopies in the round sphere. -/
def Installed (m : ℕ) (a : ℕ → ℂ) (ρ : ℝ) (k : Loop) : List Stage → Loop → Prop
  | [], b => Isotopic b k
  | t :: ts, b => Cabling m a t ρ ∧ Isotopic b (RudolphLongitude.core m a t ρ) ∧
      Installed m a ρ k ts (satellite m a t ρ)

abbrev Tail_Stmt : Prop :=
  ∀ m a t, 0 < m → a 0 = 0 → Contact m a t → t.after = t.before.gcd t.β →
    ∀ g : ℂ → ℂ, AnalyticAt ℂ g 0 → g 0 = 0 → Through a t (fun u => g (u^t.after)) →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Track (satellite m a t ρ) (braid (m/t.after) g (ρ^t.after))

abbrev Chain_Stmt : Prop :=
  ∀ k (R : Representative k), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    Installed R.m R.a ρ k R.ts standard

abbrev Algebraic_Stmt : Prop :=
  ∀ k, Algebraic k → ¬ Isotopic k standard → ∃ R : Representative k,
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Installed R.m R.a ρ k R.ts standard

end Frontier.RudolphCableChain
end
