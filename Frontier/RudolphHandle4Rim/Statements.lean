module

public import Frontier.RudolphHandle4Radial.Proofs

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

namespace Frontier.RudolphHandle4Rim

open Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphCircle FreeAddCommGroup
variable {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X} {n p q : ℕ}

/-- The actual companion longitude on the outer edge of exactly the
same shell as the bridge. No degree choice on a different tube. -/
def Companion {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (B : Bridge (forward R) n p q) (r : C(Circle,Slice Z A h)) : Prop :=
  ∃ (a : Circle) (b v : ℝ) (C : Book ↥(shell p q)) (e : C(↥(shell p q),↥A)),
    Pattern p q b C ∧ Function.Injective e ∧
    (∀ t y, D.flow.go (t,e y) = e (C.flow.go (t/n,y))) ∧
    (∀ s, ∃ y, y.val = spin p q v (arc p q a s) ∧ Z.proj (B.edge s).val = (e y).val) ∧
    ∀ u, ∃ y, y.val = spin p q v (u,4) ∧ Z.proj (r u).val = (e y).val

def Null {Y : Type} [TopologicalSpace Y] (r : C(Circle,Y)) :=
  ∃ w, boundary2 w = push₁ r (of turn.toContinuousMap)

abbrev Chain_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (r u : C(Circle,Y)),
    u.Homotopic r → Null r → ∀ c : C₁ Circle, boundary1 c = 0 →
      ∃ w, boundary2 w = push₁ u c

abbrev Actual_Stmt : Prop :=
  ∀ {u m : ℕ} {K : Fin u → Loop} {idx : Fin m → Fin u} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A},
    History G D →
    ∀ {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
      (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x,
      ∃ (B : Family G.D (forward R)) (r : Fin G.N → C(Circle,Slice Z A h)),
      (∀ i, Located (D := D) (B i) ∧ Companion (D := D) (B i) (r i) ∧
        Function.Injective (r i) ∧ (Null (r i) → ∃ w, boundary2 w = strip (B i))) ∧
      ∀ P : Handles G.D (Slice Z A h), Ranges P B → ∀ k : Type, ∀ _ : Field k,
        (Fintype.card (Crop G.D) ≤ Module.finrank k (H1 k (Slice Z A h)) ∨ Independent B) →
        ∃ T : Tests P (forward R) k, ∀ z : closed k (Slice Z A h), ∀ i j,
          samples T z i j = readCell (B i) z j

end Frontier.RudolphHandle4Rim
end
