module

public import Frontier.RudolphModel5.Proofs
public import Frontier.RudolphSmall.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphSeparate5

open Frontier.RudolphSmall Frontier.RudolphModel5 Set

abbrev Clear_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U : Set X)
    (x : H1 ℝ X), x ∈ vanishing U → ∃ z : closed ℝ X,
      Submodule.Quotient.mk z = x ∧ ∀ e : Edge ↥U, z.val ((inc U).comp e) = 0

abbrev Pair_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X),
    IsOpen U → IsOpen V → U ∪ V = univ → ∀ c : C₂ X, boundary2 c = 0 →
    ∀ b : LinearMap.BilinForm ℝ (H1 ℝ X), reads c b → vanishing V ≤ b.orthogonal (vanishing U)

abbrev Cover_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (i : C(Y,X)),
    IsCoveringMap i → ∀ A U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ →
    (∃ f : C(↥U,X), range f ⊆ A ∧ ContinuousMap.Homotopic (inc U) f) →
    (∃ f : C(↥V,X), range f ⊆ A ∧ ContinuousMap.Homotopic (inc V) f) →
    ∀ c : C₂ Y, boundary2 c = 0 →
    ∀ b : LinearMap.BilinForm ℝ (H1 ℝ Y), reads c b →
      vanishing (i ⁻¹' A) ≤ b.orthogonal (vanishing (i ⁻¹' A))

end Frontier.RudolphSeparate5
end
