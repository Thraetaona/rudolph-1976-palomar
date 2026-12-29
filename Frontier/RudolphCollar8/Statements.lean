module

public import Frontier.RudolphForest8B.Proofs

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
namespace Frontier.RudolphCollar8

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

def Meter (e : Local) (a : ℝ) (j : C(P × Circle,E)) (u : Circle → P) (b : Bool) :=
  ∀ z w, ∃ v, j (u (orient b z),v) = ringAt e a (z,w)

def Tight (e : Local) (a : ℝ) (j : C(P × Circle,E)) (u : Circle → P) (b s : Bool) :=
  ∀ z w, j (u (orient b z),w) = ringAt e a (z,orient s w)

abbrev Shear_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d e r}, RudolphTube.Tube d e r →
    ∀ {a}, 0 < a → a < r → ∀ {P : Type} [TopologicalSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Parts W e a P i j →
    ∀ {u : Circle → P} {q}, Along e a j u q → Fiberwise q → Untwisted q →
    ∀ {l}, Roots W i j l →
    ∃ i' j' b, Parts W e a P i' j' ∧ Roots W i' j' l ∧ Meter e a j' u b

abbrev Mark_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d e r}, RudolphTube.Tube d e r →
    ∀ {a}, 0 < a → a < r → Slopes e a → (∀ k, Ready (W k) (1/4)) →
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Parts W e a P i j →
    ∀ {l u b}, Roots W i j l → Meter e a j u b →
    ∃ s i' j', Layout W e a s P i' j' ∧ Roots W i' j' l ∧ Tight e a j' u b s


end Frontier.RudolphCollar8
end
