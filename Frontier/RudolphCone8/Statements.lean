module

public import Frontier.RudolphJacobi8.Proofs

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
open Frontier.RudolphJacobi8
namespace Frontier.RudolphCone8

def Normal (h : E → E) (x : E) : Prop :=
  ∃ c : E → ℝ, DifferentiableAt ℝ c x ∧ 0 < c x ∧
    ∀ᶠ y in 𝓝 x, radiusSq (h y) - 1 = c y * (normSq y.1 - 1)

def Round (T : Chart) : Prop :=
  ∃ h : E → E, ∀ x ∈ solid (1/4), h (put x) = T x ∧
    Function.Injective (fderiv ℝ h (put x)) ∧
    (∀ᶠ p in 𝓝 (put x), ContDiffAt ℝ ∞ h p ∧ (h p ∈ sphere3 ↔ p.1 ∈ circle1)) ∧
    Positive h (put x) ∧ Normal h (put x)

abbrev Out_Stmt : Prop :=
  ∀ f : E → E, Normal f (1,0) →
    0 < fderiv ℝ (radiusSq ∘ f) ((1:ℂ),0) ((1:ℂ),0)

abbrev Cover_Stmt : Prop :=
  ∀ {h F : E → E} {x}, DifferentiableAt ℝ F x → Normal h (F x) →
    ‖x.1‖ = 1 → ∀ p : ℕ, 0 < p → (∀ y, (F y).1 = y.1^p) → Normal (h ∘ F) x

end Frontier.RudolphCone8
end
