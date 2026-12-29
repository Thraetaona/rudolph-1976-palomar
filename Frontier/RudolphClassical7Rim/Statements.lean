module

public import Frontier.RudolphClassical7Motion.Proofs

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
namespace Frontier.RudolphClassical7Rim

def Collar (k d : Loop) :=
  SmoothNear circle1 d ∧ EqOn d k circle1 ∧ ∀ z ∈ circle1, 0 < outward d z

abbrev Read_Stmt : Prop :=
  ∀ {k d}, Knot k → Collar k d → ∃ r : E → ℂ, ∀ z ∈ circle1,
    (∀ᶠ x in 𝓝 (k z), ContDiffAt ℝ ∞ r x ∧ (x ∈ sphere3 → r x ∈ circle1)) ∧
    ∀ᶠ y in 𝓝 z, r (d y) = y

abbrev Extend_Stmt : Prop :=
  ∀ {k d}, Knot k → Collar k d → ∀ Δ : Loop, SmoothNear circle1 Δ →
    EqOn Δ 0 circle1 → ∃ P : E → E, ContDiff ℝ ∞ P ∧ EqOn P 0 sphere3 ∧
      ∀ z ∈ circle1, ∀ᶠ y in 𝓝 z, P (d y) = Δ y

end Frontier.RudolphClassical7Rim
end

