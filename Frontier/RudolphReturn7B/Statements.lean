module

public import Frontier.RudolphReturn7A.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7B
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

abbrev Speed_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {f : X → ℝ} {x : X} {s : ℝ},
    ContinuousAt f x → s ≠ 0 → cis (s * f x) = 1 →
    ∀ᶠ y in 𝓝 x, cis (s * f y) = 1 → f y = f x

abbrev Axis_Stmt : Prop :=
  ∀ {p q : ℕ} {b : ℝ} {A : Book ↥(shell p q)}, 0 < p → 0 < q → p.Coprime q →
    Pattern p q b A → Separate A {x | ¬ Core x}

abbrev Basis_Stmt : Prop :=
  ∀ {b : ℝ} {D : Book ↥(outside initial (1/4))},
    (∀ x, D.phase x = direction x.val.2) →
    (∀ t x, (D.flow.go (t,x)).val = RudolphBookBasis.rotate b t x.val) →
    Separate D (faceSet initial (1/4))

end Frontier.RudolphReturn7B
end
