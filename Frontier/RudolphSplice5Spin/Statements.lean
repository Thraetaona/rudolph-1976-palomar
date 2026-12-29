module

public import Frontier.RudolphBook4Induct.Proofs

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

namespace Frontier.RudolphSplice5Spin

/-- A sphere symmetry on the full solid, including its core. -/
def Acts (T : Chart) (r : ℝ) (σ : Point → Point) :=
  ∃ h : ↥sphere3 ≃ₜ ↥sphere3, ∀ (x : ↥sphere3) y, y ∈ solid r → x.val = T y →
    (h x).val = T (σ y)

def starPair (y : Point) : Point := (y.1⁻¹,conj y.2)

abbrev Extend_Stmt : Prop :=
  ∀ {T r}, Ready T r → ∀ t, Acts T r (roll 0 t)

abbrev Resize_Stmt : Prop :=
  ∀ {T r}, Ready T r → Acts T r starPair →
    ∀ s : ℂ, s ≠ 0 → 4 * ‖s‖ ≤ r → Acts (resize T s) 4 starPair

abbrev Cable_Stmt : Prop :=
  ∀ {T}, Tube T 4 → Acts T 4 starPair → ∀ p q : ℕ, 0 < p →
    Acts (cable T p q) (1/4) starPair

end Frontier.RudolphSplice5Spin
end
