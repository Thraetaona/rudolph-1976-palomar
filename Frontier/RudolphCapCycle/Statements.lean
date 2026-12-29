module

public import Frontier.RudolphThree.Proofs
public import Frontier.RudolphOriented.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCapCycle
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSmall Frontier.RudolphMayer Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Vanish (X : Type) [TopologicalSpace X] : Prop :=
  ∀ c : C₂ X, boundary2 c = 0 → ∃ b : C₃ X, boundary3 b = c

/-- A map homotopic to the identity squeezes the overlap into the
embedded piece. Its complement is fixed by the given transformation. -/
abbrev Hold_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (v : X ≃ₜ X)
    (i : C(Y,X)), Topology.IsEmbedding i → Vanish Y →
    (∀ y, v (i y) ∈ Set.range i) →
    ∀ (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ∀ (f : C(X,X)), Nonempty ((ContinuousMap.id X).Homotopy f) →
    (∀ y ∈ U, f y ∈ Set.range i) → (∀ y ∈ V, v (f y) = f y) →
    ∀ c : C₂ X, boundary2 c = 0 → RudolphOriented.preserves v c

abbrev Small_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X),
    IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ∀ c : C₂ X, boundary2 c = 0 →
    ∃ y ∈ small U V Δ2, boundary2 y = 0 ∧ ∃ b : C₃ X, boundary3 b = y - c

end
end Frontier.RudolphCapCycle
