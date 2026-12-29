module

public import Frontier.RudolphHandle4Cycles.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Tests

open Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphCircle FreeAddCommGroup
variable {Y : Type} [TopologicalSpace Y] {N : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k]

abbrev Family (D : Forest N) (f : C(Y,Y)) :=
  ∀ i, Bridge f (D.copies i) (D.p i) (D.q i)

def picked (B : Family D f) (x : Crop D) : C₁ Y :=
  cell (B x.1) (offset (D.copies x.1) (D.p x.1) (D.q x.1) x.2.1 x.2.2.1 x.2.2.2)

def generated (s : Set (C₁ Y)) : AddSubgroup (C₁ Y) :=
  AddSubgroup.closure s ⊔ AddMonoidHom.range boundary2

/-- Ordinary integral homology inputs, independent of any field, on the
same page as the explicit rigid bridges. Only a cropped box of
n(p-1)(q-1) cells per node is needed for the local comparisons. -/
structure Ranges (P : Handles D Y) (B : Family D f) : Prop where
  bound : 2 * P.g ≤ Fintype.card (Crop D)
  access : ∀ i, Joined P.home ((B i).edge 0)
  caps : ∀ i, ∃ w, boundary2 w = strip (B i)
  span : ∀ c : C₁ Y, boundary1 c = 0 →
    c ∈ generated (Set.range (picked B))
  inside : ∀ x : Crop D, picked B x ∈ generated
    {d | ∃ i, P.node i.1 = x.1 ∧ d = of (P.edge i).toContinuousMap}

/-- Exact integral coordinates on the cropped cells also suffice in place
of a rank lower bound. The coefficients have no presumed dynamics. -/
def Independent (B : Family D f) : Prop :=
  ∀ a : Crop D → ℤ, ∀ w, boundary2 w = ∑ x, a x • picked B x → ∀ x, a x = 0

abbrev Test_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
    {P : Handles D Y} {B : Family D f}, Numeric D S → S ≠ 0 → Ranges P B →
    ∀ k : Type, ∀ _ : Field k,
      (Fintype.card (Crop D) ≤ Module.finrank k (H1 k Y) ∨ Independent B) →
      ∃ T : Tests P f k, ∀ z : closed k Y, ∀ i j, samples T z i j = readCell (B i) z j

abbrev Actual_Stmt : Prop :=
  ∀ {u m : ℕ} {K : Fin u → Loop} {idx : Fin m → Fin u} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A},
    History G D →
    ∀ {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
      (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x,
      ∃ B : Family G.D (forward R), (∀ i, Located (D := D) (B i)) ∧
      ∀ P : Handles G.D (Slice Z A h), Ranges P B → ∀ k : Type, ∀ _ : Field k,
        (Fintype.card (Crop G.D) ≤ Module.finrank k (H1 k (Slice Z A h)) ∨ Independent B) →
        ∃ T : Tests P (forward R) k, ∀ z : closed k (Slice Z A h), ∀ i j,
          samples T z i j = readCell (B i) z j

end Frontier.RudolphHandle4Tests
end
