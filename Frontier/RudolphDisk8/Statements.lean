module

public import Frontier.RudolphGate8.Proofs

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
open Frontier.RudolphBook4Join Frontier.RudolphForest8
set_option maxHeartbeats 2000000
open Frontier.RudolphCollar8
open Frontier.RudolphFilled Frontier.RudolphPhase Frontier.RudolphGate8 Frontier.RudolphSurface7IWall Frontier.RudolphZHolonomy
namespace Frontier.RudolphDisk8

def Pinned {Y : Type} [TopologicalSpace Y] {m : ℕ} (l : Fin m → C(Circle,Y)) :=
  ∀ {y : Y} (a : ∀ z, Path y z),
    ∃ u : Fin m → Travel y, (∀ k, Free (valueAt a (l k)) (u k)) ∧ (List.ofFn u).sum = 0

abbrev Fill_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (p : C(Circle,Y)) (b : Bool)
    (g : C(↥disk2,Y)), (∀ z, p (orient b z) = g ⟨z,(Circle.norm_coe z).le⟩) →
    p.Homotopic (ContinuousMap.const Circle (g ⟨0,by simp [disk2]⟩))

abbrev Pin_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : Local} {a : ℝ}
    {s : Bool} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}
    {A : ∀ k, Book (Piece W k)} {Q : Book ↥(outer e a)} {B : Book ↥(full d e a)},
    Layout W e a s P i j → Fits i j A Q → Linked W e a s i j →
    ∀ H : Quot (bindRim e a Q.phase) ≃ₜ ↥(page B.phase),
    (∀ (z : ↥(page Q.phase)) (t : ℝ),
      (B.flow.go (t,(H (Quot.mk _ (.inl z))).val)).val.val = (Q.flow.go (t,z.val)).val) →
    ∀ {Y : Type} [TopologicalSpace Y] (J : Y ≃ₜ ↥(page B.phase)),
    ∃ (l : Fin m → C(Circle,P)) (f : C(P,Y)),
      Roots W i j l ∧ (∀ z, (J (f z)).val.val.val = j (z,1)) ∧
        Pinned (fun k => f.comp (l k))

end Frontier.RudolphDisk8
end
