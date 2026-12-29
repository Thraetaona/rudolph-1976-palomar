module

public import Frontier.RudolphStokes.Proofs
public import Frontier.RudolphSmall.Proofs
public import Frontier.RudolphShiftHomology.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFour
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphSmall Frontier.RudolphShiftHomology FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def push₄ (p : C(X,Y)) : C₄ X →+ C₄ Y := FreeAddCommGroup.map (fun e => p.comp e)

def prism₃ {f g : C(X,Y)} (H : f.Homotopy g) : C₃ X →+ C₄ Y := lift fun d =>
  of (⟨fun z => H (z.val.1,d ⟨z.val.2,z.property.1,z.property.2.1⟩),by fun_prop⟩ : Four Y) -
  of (⟨fun z => H (z.val.2.1,d ⟨(z.val.1,z.val.2.2),z.property.1,z.property.2.1.trans z.property.2.2⟩),by fun_prop⟩ : Four Y) +
  of (⟨fun z => H (z.val.2.2.1,d ⟨(z.val.1,z.val.2.1,z.val.2.2.2),z.property.1.trans z.property.2.1,z.property.2.2⟩),by fun_prop⟩ : Four Y) -
  of (⟨fun z => H (z.val.2.2.2,d ⟨(z.val.1,z.val.2.1,z.val.2.2.1),z.property.2.1,z.property.2.2⟩),by fun_prop⟩ : Four Y)

def ThirdZero (X : Type) [TopologicalSpace X] : Prop :=
  ∀ c : C₃ X, boundary3 c = 0 → ∃ y, boundary4 y = c

abbrev Prism_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X,Y)}
    (H : f.Homotopy g) (c : C₃ X),
    boundary4 (prism₃ H c) = push₃ g c - push₃ f c - prism₂ H (boundary3 c)

abbrev Split_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V →
    U ∪ V = Set.univ → ∀ z : C₄ X, boundary4 z ∈ small U V Δ3 →
    ∃ y ∈ small U V Δ4, boundary4 y = boundary4 z

abbrev Circle_Stmt : Prop := ThirdZero Circle

end
end Frontier.RudolphFour
