module

public import Frontier.RudolphBook4Collar.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar
namespace Frontier.RudolphBook4Unmarked

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

/-- The entire common-meridian decomposition without any rim requirement. -/
structure Parts (W : Fin m → Chart) (e : OpenPartialHomeomorph E E) (a : ℝ)
    (P : Type) [TopologicalSpace P] (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) :
    Prop where
  left : Function.Injective i
  right : Function.Injective j
  cover : outer e a = range i ∪ range j
  seam : ∀ (k : Fin m) (x : Piece W k) (u : P) (v : Circle),
    i ⟨k,x⟩ = j (u,v) → ∃ z : Circle, x.val = face (W k) z v ∧
      ∀ (w : Circle) (y : Piece W k), y.val = face (W k) z w → i ⟨k,y⟩ = j (u,w)

/-- Each normal circle lies setwise on one connector fiber. No choice of
parameter, sign, twist, or longitude identification is part of the input. -/
structure Unmarked (W : Fin m → Chart) (e : OpenPartialHomeomorph E E) (a : ℝ)
    (P : Type) [TopologicalSpace P] (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) :
    Prop extends Parts W e a P i j where
  onFiber : ∀ z : Circle, ∃ u : P, ∀ w : Circle, ∃ v : Circle, j (u,v) = ringAt e a (z,w)

abbrev Measure_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d e r}, RudolphTube.Tube d e r →
    ∀ {a}, 0 < a → a < r → Slopes e a → (∀ k, Ready (W k) (1/4)) →
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Parts W e a P i j →
    ∃ f : C(Torus,Circle), Untwisted f ∧ ∀ p u v, j (u,v) = ringAt e a p → f p = v

abbrev Mark_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d e r}, RudolphTube.Tube d e r →
    ∀ {a}, 0 < a → a < r → Slopes e a → (∀ k, Ready (W k) (1/4)) →
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Unmarked W e a P i j →
    ∃ s i' j', Layout W e a s P i' j'

end Frontier.RudolphBook4Unmarked
end
