module

public import Frontier.RudolphPageCups.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStokes
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSingular
  Frontier.RudolphPageH1 Frontier.RudolphPageCups Frontier.RudolphCircle
  Frontier.RudolphStep FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k : Type} [Field k] {X Y B : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

/-- Vertices 0000, 1000, 1100, 1110, 1111. -/
abbrev Δ4 := {z : I × I × I × I //
  z.2.2.2 ≤ z.2.2.1 ∧ z.2.2.1 ≤ z.2.1 ∧ z.2.1 ≤ z.1}

abbrev Four (X : Type) [TopologicalSpace X] := C(Δ4,X)
abbrev C₄ (X : Type) [TopologicalSpace X] := FreeAddCommGroup (Four X)

def d0 (d : Four X) : Tet X := ⟨fun z =>
  d ⟨(1,z.val),z.property.1,z.property.2,le_top⟩,by fun_prop⟩
def d1 (d : Four X) : Tet X := ⟨fun z =>
  d ⟨(z.val.1,z.val),z.property.1,z.property.2,le_rfl⟩,by fun_prop⟩
def d2 (d : Four X) : Tet X := ⟨fun z =>
  d ⟨(z.val.1,z.val.2.1,z.val.2),z.property.1,le_rfl,z.property.2⟩,by fun_prop⟩
def d3 (d : Four X) : Tet X := ⟨fun z =>
  d ⟨(z.val.1,z.val.2.1,z.val.2.2,z.val.2.2),le_rfl,z.property.1,z.property.2⟩,by fun_prop⟩
def d4 (d : Four X) : Tet X := ⟨fun z =>
  d ⟨(z.val.1,z.val.2.1,z.val.2.2,0),bot_le,z.property.1,z.property.2⟩,by fun_prop⟩

def boundary4 : C₄ X →+ C₃ X :=
  lift fun d => of (d0 d) - of (d1 d) + of (d2 d) - of (d3 d) + of (d4 d)

def vol (z : closed k X) (u : Tet X → k) : C₄ X →+ k :=
  lift fun d => z.val (e01 (f3 (d4 d))) * u (d0 d)

def dg (g : Edge X → k) (a : Tri X) := g (e01 a) + g (e12 a) - g (e02 a)

def secondRaw (H : X → ℝ) (g : Edge X → k) (d : Tet X) : k :=
  (step k H (e01 (f3 d) 1) - step k H (e01 (f3 d) 0)) * dg g (f0 d)

def away (H : X → ℝ) : AddSubgroup (C₃ X) :=
  AddSubgroup.closure {a | ∃ d : Tet X, (∀ u, H (d u) ≠ 0) ∧ a = of d}

variable {A : Set B} {F : Motion ↥A} {p : Y → B} {h : Y → ℝ}

/-- A finite piece of the oriented filling with its boundary prescribed near
the zero slice. All other tetrahedra in the boundary may be arbitrary,
provided their entire images miss the zero level. -/
def Filling (L : Lines F p h) (i : C(↥(p ⁻¹' A),X)) (H : X → ℝ) (c : C₂ ↥(level p A h))
    (D : C₄ X) : Prop :=
  ∃ s t : ℝ, s < 0 ∧ 0 ≤ t ∧
    boundary4 D - push₃ i (prism₂ (slab L s t) c) ∈ away H

abbrev Stokes_Stmt : Prop :=
  ∀ {k X Y B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    {A : Set B} {F : Motion ↥A} {p : Y → B} {h : Y → ℝ}
    (L : Lines F p h) (i : C(↥(p ⁻¹' A),X)) (H : X → ℝ), Continuous H →
    (∀ y, H (i y) = h y.val) →
    ∀ (c : C₂ ↥(level p A h)), boundary2 c = 0 → ∀ D, Filling L i H c D →
    ∀ (ω : LinearMap.BilinForm k (H1 k ↥(level p A h))),
    (∀ z w, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c) →
    ∀ (z : closed k X) (g : Edge X → k) (w : closed k ↥(p ⁻¹' A)),
      (∀ e, g (i.comp e) = w.val e) → ∀ t,
      vol z (secondRaw H g) D =
        -ω (pull k (i.comp (slice L t)) (Submodule.Quotient.mk z))
           (pull k (slice L t) (Submodule.Quotient.mk w))

end
end Frontier.RudolphStokes
