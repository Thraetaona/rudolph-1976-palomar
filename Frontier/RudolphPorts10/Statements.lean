module

public import Frontier.RudolphSew10.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
open Frontier.RudolphPower9 Frontier.RudolphConnector9 Frontier.RudolphSew10
namespace Frontier.RudolphPorts10

def low (a : ℂ) (n : ℕ) : C(Disc,R) :=
  ⟨fun z => ↑(1 + a * z.val^n),OnePoint.continuous_coe.comp (by fun_prop)⟩

def high (a : ℂ) (n : ℕ) : C(Disc,R) :=
  ⟨fun z => poleAt (a * z.val^n),pole.1.comp (by fun_prop)⟩

abbrev Ports_Stmt : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {a : ℂ}, a ≠ 0 →
    Local (low a n) ∧ Local (high a n) ∧
    Germ (low a n) .one includeCore ∧ Germ (high a n) .pole includeCore ∧
    ∞ ∈ range (high a n) ∧ ∞ ∉ range (low a n) ∧
    (∀ x : ℂ, (↑x : R) ∈ range (low a n) ↔ ‖x-1‖ ≤ ‖a‖) ∧
    (∀ x : ℂ, (↑x : R) ∈ range (high a n) ↔ ‖a‖⁻¹ ≤ ‖x‖) ∧
    ∀ (z : Core) (x : ℂ),
      (low a n (includeCore z) = ↑x → ‖x-1‖ < ‖a‖) ∧
      (high a n (includeCore z) = ↑x → ‖a‖⁻¹ < ‖x‖)

end Frontier.RudolphPorts10
end
