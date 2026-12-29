module

public import Frontier.RudolphSplice5Mark.Proofs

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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
open Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Window
open Frontier.RudolphSplice5Turn Frontier.RudolphSplice5Sides
open Frontier.RudolphSplice5Mark
namespace Frontier.RudolphSplice5Refit

/-- A local smooth frame, alone. No charts at positive radius, products,
pieces or other books are required. -/
def Bare (s : ℝ) (k : Loop) :=
  ∃ h : E → E, ∀ p ∈ Core, h p = k p.1 ∧ Function.Injective (fderiv ℝ h p) ∧
    (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ h x ∧ (h x ∈ sphere3 ↔ x.1 ∈ circle1)) ∧
    (s*p.1.im ≤ 3/8 → h =ᶠ[𝓝 p] RudolphSplice5Germ.base)

def Framing := ∀ s : ℝ, s^2 = 1 → ∀ k, FreeSide s k → Bare s k

abbrev Twist_Stmt : Prop :=
  ∀ {s k T β}, Centered k T → Turn s β → Centered k (twist T β)

abbrev Refit_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {s k}, s^2 = 1 → FreeSide s k → Bare s k →
    SumBook W k → Refit W s k

abbrev Framing_Stmt : Prop :=
  Framing → ∀ {m : ℕ} (W : Fin m → Chart), Unary W

end Frontier.RudolphSplice5Refit
end
