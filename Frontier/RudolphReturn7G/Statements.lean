module

public import Frontier.RudolphReturn7F.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7G
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphReturn7F

abbrev Ray_Stmt : Prop :=
  ∀ {u v w : ℂ}, ‖u‖ < 1 → ‖u - v‖ = 1 → ‖u - w‖ = 1 →
    direction v = direction w → v = w

abbrev Axis_Stmt : Prop :=
  ∀ {p q : ℕ} {b : ℝ} {A : Book ↥(shell p q)}, 0 < p → 0 < q → p.Coprime q →
    Pattern p q b A → Rotational A {x | ¬ Core x}

abbrev Basis_Stmt : Prop :=
  ∀ {b : ℝ} {D : Book ↥(outside initial (1/4))},
    (∀ x, D.phase x = direction x.val.2) →
    (∀ t x, (D.flow.go (t,x)).val = RudolphBookBasis.rotate b t x.val) →
    Rotational D (faceSet initial (1/4))

end Frontier.RudolphReturn7G
end
