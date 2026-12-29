module

public import Frontier.RudolphBook4Bridge.Proofs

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
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Graph Frontier.RudolphBook4Bridge Frontier.RudolphPatternChart
open Filter
namespace Frontier.RudolphBook4Join

/-- Fiber products to be merged are either disjoint or agree exactly on a
whole fiber, with its meridian parameter. -/
def Compatible {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (i : C(P × Circle,E)) (j : C(Q × Circle,E)) :=
  ∀ x y u v, i (x,u) = j (y,v) → u = v ∧ ∀ w, i (x,w) = j (y,w)

abbrev Fuse_Stmt : Prop :=
  ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [CompactSpace Q]
    (i : C(P × Circle,E)) (j : C(Q × Circle,E)),
    Function.Injective i → Function.Injective j → Compatible i j →
    ∃ (S : Set E) (_ : CompactSpace ↥S) (F : C(↥S × Circle,E)),
      Function.Injective F ∧ range F = range i ∪ range j ∧
      (∀ x, ∃ a : ↥S, ∀ w, F (a,w) = i (x,w)) ∧
      (∀ y, ∃ a : ↥S, ∀ w, F (a,w) = j (y,w)) ∧
      ∀ a, (∃ x, ∀ w, F (a,w) = i (x,w)) ∨ ∃ y, ∀ w, F (a,w) = j (y,w)

/-- A decomposition on an independently chosen tubular neighborhood of the
sum. The disk, its parametrization and its framing have no role here. -/
structure Built {m : ℕ} (W : Fin m → Chart) (T : Chart) (R : ℝ)
    (P : Type) [TopologicalSpace P] (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) :
    Prop where
  left : Function.Injective i
  right : Function.Injective j
  cover : RudolphBookSatellite.outside T R = range i ∪ range j
  seam : ∀ (k : Fin m) (x : Piece W k) (u : P) (v : Circle),
    i ⟨k,x⟩ = j (u,v) → ∃ z : Circle, x.val = face (W k) z v ∧
      ∀ (w : Circle) (y : Piece W k), y.val = face (W k) z w → i ⟨k,y⟩ = j (u,w)
  rim : ∀ z, ∃ u : P, ∀ w, j (u,w) = ray T (z,w) R

def SumBook {m : ℕ} (W : Fin m → Chart) (k : Loop) :=
  ∃ T R, RudolphBookSatellite.Tube T R ∧ Independent k T ∧
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (i : C(PiecesOf W,E)) (j : C(P × Circle,E)), Built W T R P i j

abbrev Layout_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k}, SumBook W k → (∀ u, Ready (W u) (1/4)) →
    ∀ {d e r}, Disk k d → RudolphTube.Tube d e r →
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < r ∧
      ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
        (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)), Layout W e a s ↥S i j

end Frontier.RudolphBook4Join
end
