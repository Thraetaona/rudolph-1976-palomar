module

public import Frontier.RudolphCircle.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSmall
open Frontier.RudolphSingular Frontier.RudolphCircle FreeAddCommGroup
noncomputable section

def incl {X : Type} [TopologicalSpace X] (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Integral chains supported simplex by simplex in U or V. -/
def small {X : Type} [TopologicalSpace X] (U V : Set X) (D : Type) [TopologicalSpace D] :
    AddSubgroup (FreeAddCommGroup C(D,X)) :=
  (FreeAddCommGroup.map (fun f : C(D,U) => (incl U).comp f)).range ⊔
  (FreeAddCommGroup.map (fun f : C(D,V) => (incl V).comp f)).range

/-- Low-dimensional excision in the direction needed for the disk exterior.
The prescribed boundary is fixed on the nose, with no subdivision remaining. -/
abbrev Split_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    (∀ z : C₂ X, boundary2 z ∈ small U V unitInterval →
      ∃ y ∈ small U V Δ2, boundary2 y = boundary2 z) ∧
    (∀ z : C₃ X, boundary3 z ∈ small U V Δ2 →
      ∃ y ∈ small U V Δ3, boundary3 y = boundary3 z)

end
end Frontier.RudolphSmall
