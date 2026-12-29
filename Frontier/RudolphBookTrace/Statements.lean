module

public import Frontier.RudolphBookScale.Proofs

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

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook

open Frontier.RudolphBookScale
namespace Frontier.RudolphBookTrace

def velocity (ts : List Stage) (b : ℝ) : ℝ :=
  match ts with
  | [] => b
  | t::_ => t.p / (t.q:ℝ)

/-- The list runs inside to outside. For every physical shell, retain
its prescribed collar speeds and winding in a single global motion. -/
def Traces {X : Type} [TopologicalSpace X] (D : Book X) (ts : List Stage) (b : ℝ) :=
  ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
    ∃ C, Pattern t.p t.q (velocity ys b) C ∧ Includes C D t.after

abbrev Nest_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ b, ∃ D, Marked (model a ρ ts) (1/4) b D ∧ Traces D ts b

abbrev Signed_Stmt : Prop :=
  ∀ k (R : Representative k), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Realized R ρ ∧ ∀ s,
    let T := model R.a ρ R.ts
    ∃ U, Realizes (sign s k) U ∧ ∃ h, Transports T U (1/4) s h ∧
      ∀ b, ∃ A B, Marked T (1/4) b A ∧ Traces A R.ts b ∧
        Marked U (1/4) (oriented s b) B ∧ Preserves h A B ∧ Traces B R.ts b

end Frontier.RudolphBookTrace
end
