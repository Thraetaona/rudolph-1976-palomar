module

public import Frontier.RudolphHandle4Bond.Proofs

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

namespace Frontier.RudolphHandle4Mounted

open Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Bond Frontier.RudolphBookSum
  Frontier.RudolphDiskExterior Frontier.RudolphFilled

def StrongHistory {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {X : Type} [TopologicalSpace X]
    (G : Diagram K idx pos) (D : Book X) : Prop :=
  ∀ j, Strong D (G.rep (idx j)).ts 0

abbrev Install_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {W : Fin m → RudolphBookSatellite.Chart} {A : ∀ k, Book (Piece W k)},
    (∀ j, Strong (A j) (G.rep (idx j)).ts 0) →
    ∀ {e : OpenPartialHomeomorph E E} {a : ℝ} {side : Bool}
      {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {D : Book ↥(outer e a)}, Fits i j A D →
    ∀ {d : Loop} {H : Book ↥(full d e a)}, Capping D H → StrongHistory G H

abbrev Actual_Stmt : Prop :=
  ∀ {u m : ℕ} {K : Fin u → Loop} {idx : Fin m → Fin u} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A},
    StrongHistory G D →
    ∀ {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
      (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x,
      ∃ (B : Family G.D (forward R)) (r : Fin G.N → C(Circle,Slice Z A h)),
      ∀ i, Located (D := D) (B i) ∧ Companion (D := D) (B i) (r i) ∧
        Function.Injective (r i) ∧ Null (r i) ∧ ∃ w, boundary2 w = strip (B i)

end Frontier.RudolphHandle4Mounted
end
