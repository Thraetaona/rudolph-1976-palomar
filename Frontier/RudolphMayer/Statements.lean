module

public import Frontier.RudolphSmall.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMayer
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSmall FreeAddCommGroup Set
noncomputable section
variable {X : Type} [TopologicalSpace X]

def left (U V : Set X) : C(↥(U ∩ V), U) :=
  ⟨Set.inclusion inter_subset_left,continuous_inclusion _⟩
def right (U V : Set X) : C(↥(U ∩ V), V) :=
  ⟨Set.inclusion inter_subset_right,continuous_inclusion _⟩

/-- Even for a noncontractible second piece it suffices that the distinguished
loop bounds in that piece. The ambient space only needs acyclicity in degrees
one and two. No finiteness, fundamental group or boundary condition occurs. -/
abbrev Mayer_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = univ →
    (∀ c : C₁ X, boundary1 c = 0 → ∃ y, boundary2 y = c) →
    (∀ c : C₂ X, boundary2 c = 0 → ∃ y, boundary3 y = c) →
    ∀ {b : ↥(U ∩ V)} (t : Path b b), Integral t →
    (∃ y, boundary2 y = push₁ (right U V) (of t.toContinuousMap)) →
    Integral (t.map (left U V).continuous)

/-- Geometric corollary. An open tube and a retraction on its punctured
part are sufficient. No integral homology group is assumed. -/
abbrev Tube_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ a : X, (ContinuousMap.const X a).Homotopic (ContinuousMap.id X) →
    ∀ b : V, (ContinuousMap.const V b).Homotopic (ContinuousMap.id V) →
    ∀ (i : C(Circle, ↥(U ∩ V))) (r : C(↥(U ∩ V), Circle)),
    (i.comp r).Homotopic (ContinuousMap.id _) → (∀ z, r (i z) = z) →
    Integral ((turn.map i.continuous).map (left U V).continuous)

end
end Frontier.RudolphMayer
