module

public import Frontier.RudolphBook4Join.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
namespace Frontier.RudolphBook4Model

def put (x : Point) : E := (x.1,x.2)

/-- One real ambient extension on the full working solid torus. -/
def SmoothChart (T : Chart) :=
  ∃ h : E → E, ∀ x ∈ solid (1/4), h (put x) = T x ∧
    Function.Injective (fderiv ℝ h (put x)) ∧
    ∀ᶠ p in 𝓝 (put x), ContDiffAt ℝ ∞ h p ∧ (h p ∈ sphere3 ↔ p.1 ∈ circle1)

abbrev Independent_Stmt : Prop :=
  ∀ {k T}, Realizes k T → SmoothChart T → Independent k T

abbrev Base_Stmt : Prop := SmoothChart initial

abbrev Step_Stmt : Prop :=
  ∀ {T}, SmoothChart T → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ < 1/4 →
    ∀ {p : ℕ}, 0 < p → ∀ q : ℕ, SmoothChart (cable (resize T s) p q)

abbrev Model_Stmt : Prop :=
  ∀ m a ts, Tower m a ts → ∀ᶠ ρ in 𝓝[>] (0:ℝ), SmoothChart (model a ρ ts)

end Frontier.RudolphBook4Model
end
