module

public import Frontier.RudolphClassical7Local.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local
namespace Frontier.RudolphClassical7Track

abbrev Family := ℝ × ℂ → E
def fiber (H : Family) (t : ℝ) (z : ℂ) := H (t,z)
def Run (H : Family) := SmoothNear (J ×ˢ circle1) H ∧ ∀ t ∈ J, Knot (fiber H t)

/-- Invert the standard normal coordinates near the core. -/
def uncurl (x : E) : E := ((Real.sqrt (1-normSq x.2))⁻¹ • x.1,x.2)
def tube (H : Family) (w : ℂ) (p : ℝ × E) :=
  liftK (fiber H p.1) w (uncurl p.2)

abbrev Slope_Stmt : Prop :=
  ∀ {H}, Run H → ∀ z ∈ circle1, ∃ w : ℂ, ∀ t ∈ J, At (fiber H t) w z

abbrev Tube_Stmt : Prop :=
  ∀ {H}, Run H → ∀ (w : ℂ) t, t ∈ J → ∀ z ∈ circle1,
    tube H w (t,standard z) = H (t,z) ∧
    (∀ᶠ p in 𝓝 (t,standard z), ContDiffAt ℝ ∞ (tube H w) p) ∧
    (∀ᶠ x in 𝓝 (standard z), x ∈ sphere3 → tube H w (t,x) ∈ sphere3) ∧
    (At (fiber H t) w z → Function.Injective
      (fderiv ℝ (fun x => tube H w (t,x)) (standard z)))

abbrev Idle_Stmt : Prop :=
  ∀ {H}, Run H → ∀ {w : ℂ}, w ≠ 0 → ∀ t ∈ J, ∀ z ∈ circle1,
    (∀ᶠ y in 𝓝 z, y ∈ circle1 → H (t,y) = standard y) →
      ∀ᶠ x in 𝓝 (standard z), x ∈ sphere3 → tube H w (t,x) = x

end Frontier.RudolphClassical7Track
end

