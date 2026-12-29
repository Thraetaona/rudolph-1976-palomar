module

public import Frontier.RudolphCohom6Collar.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Band

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Frontier.RudolphCohom6Collar Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphCaps5Open Frontier.RudolphCohom6Restrict Filter

abbrev Retract_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace B] [CompactSpace B]
    (e : C(B × Radial,X)), Function.Injective e → IsClosed (remainder e) →
    ∃ U : Set X, IsOpen U ∧ remainder e ⊆ U ∧
      ∃ H : C(I × ↥U,X), (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) ∈ remainder e) ∧
        (∀ x, x.val ∈ remainder e → ∀ t, H (t,x) = x.val) ∧
        (∀ x, x.val ∉ remainder e → H (1,x) ∈ range e)

abbrev Lift_Stmt : Prop :=
  ∀ {X Y B D : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [TopologicalSpace B] [CompactSpace B]
    (e : C(B × Radial,X)), Function.Injective e → IsClosed (remainder e) →
    ∀ (i : C(Y,X)), IsCoveringMap i →
    let A := i ⁻¹' remainder e
    ∀ (γ : D → C(Circle,↥A)), Function.Injective (fun p : D × Circle => γ p.1 p.2) →
    (∀ x : A, i x.val ∈ range e ↔ ∃ b z, x = γ b z) → Nonempty (Collar A γ)

end Frontier.RudolphCohom6Band
end
