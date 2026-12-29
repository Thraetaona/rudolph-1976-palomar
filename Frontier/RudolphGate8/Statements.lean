module

public import Frontier.RudolphCollar8.Proofs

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
namespace Frontier.RudolphGate8

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

def Linked (W : Fin m → Chart) (e : Local) (a : ℝ) (s : Bool)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) : Prop :=
  ∃ (l : Fin m → C(Circle,P)) (r : C(Circle,P)) (U : C(Ann,P)) (b : Bool),
    Roots W i j l ∧ Ordered l r ∧ (∀ z, U (0,z) = r z) ∧
      Tight e a j (fun z => U (1,z)) b s

abbrev Layout_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k}, Grove W k → (∀ u, Ready (W u) (1/4)) →
    ∀ {d e r}, Disk k d → RudolphTube.Tube d e r →
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < r ∧
      ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
        (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)), Layout W e a s ↥S i j ∧ Linked W e a s i j


end Frontier.RudolphGate8
end
