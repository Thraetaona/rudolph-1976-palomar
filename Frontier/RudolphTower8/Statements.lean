module

public import Frontier.RudolphCone8.Proofs

@[expose] public section


set_option maxHeartbeats 2000000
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
open Frontier.RudolphBook4Model
open Frontier.RudolphJacobi8 Frontier.RudolphCone8
namespace Frontier.RudolphTower8

abbrev Initial_Stmt : Prop := Round initial
abbrev Next_Stmt : Prop :=
  ∀ {T}, Round T → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ < 1/4 →
    ∀ {p : ℕ}, 0 < p → ∀ q : ℕ, Round (cable (resize T s) p q)
abbrev Tower_Stmt : Prop :=
  ∀ m a ts, Tower m a ts → ∀ᶠ ρ in 𝓝[>] (0:ℝ), Round (model a ρ ts)

end Frontier.RudolphTower8
end
