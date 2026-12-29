module

public import Frontier.RudolphMark6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphSplit6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every fixed set on the unrefined trim consists of whole clopen
pieces and finitely many isolated points. -/
def Split (B : Set X) (g : X → X) : Prop :=
  ∀ t : ℕ, ∃ V : Set ↥B, IsClopen V ∧
    (∀ y ∈ V, g^[t] y.val = y.val) ∧ {y : B | g^[t] y.val = y.val ∧ y ∉ V}.Finite

abbrev Lift_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {B : Set X} {g : X → X} {v : Y ≃ₜ Y}
    {i : C(Y,X)}, IsCoveringMap i → Semiconj i v g → Split B g → Split (i ⁻¹' B) v

def fillSet {B : Type} (γ : B → C(Circle,X)) (V : Set X) : Set (Space γ) :=
  {p | Sum.elim (fun x => x ∈ V) (fun a => γ a.1 1 ∈ V) p.val}

abbrev Clopen_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] (γ : B → C(Circle,X)) (V : Set X),
    IsClopen V → IsClopen (fillSet γ V)

abbrev Finite_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P), 0 < s →
    Injective (fun b : Keys i a × Circle => D.γ b.1 b.2) →
    Split A v → (exceptional D.w).Finite

end Frontier.RudolphSplit6
end
