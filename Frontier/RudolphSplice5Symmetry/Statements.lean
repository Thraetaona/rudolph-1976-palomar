module

public import Frontier.RudolphSplice5Spin.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Spin
namespace Frontier.RudolphSplice5Symmetry

/-- Meridian reversal keeps the exact boundary longitude, also reversed.
No action on the chosen book or flow is assumed or required. -/
def Reversible (T : Chart) :=
  ∃ h : ↥(outside T (1/4)) ≃ₜ ↥(outside T (1/4)),
    ∀ x z w, x.val = face T z w ↔ (h x).val = face T z⁻¹ w⁻¹

abbrev Model_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Reversible (model a ρ ts)

abbrev Occurrences_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ W A, Sources G ρ W A → ∀ j, Reversible (W j)

end Frontier.RudolphSplice5Symmetry
end
