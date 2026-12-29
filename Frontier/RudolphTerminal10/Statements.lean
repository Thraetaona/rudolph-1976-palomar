module

public import Frontier.RudolphJoin10.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphTerminal10
open Frontier.RudolphAction9 (Acts)
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphTowers Frontier.RudolphZRoots Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookGlue Frontier.RudolphBookLoops
  Frontier.RudolphSmooth Frontier.RudolphSmoothSigned Frontier.RudolphSignedBook
  Frontier.RudolphCaps5Actual Frontier.RudolphDown9
open Frontier.RudolphConnector9 (Domain)

/-- Among all the annular points the unit return can fix only the inner
rims of terminal nodes. This uses both the copy permutation and the turn. -/
abbrev Fixed_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X} {N S : ℕ}
    {L : Forest N} {i : Fin N} {w : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x},
    Numeric L S → ∀ (V : Cut L i w) (j : Fin (L.copies i)) (z : Circle) (r : Radial),
      w.act 1 (V.circles (j,z,r)) = V.circles (j,z,r) → L.root i = i ∧ r = RudolphBookCyclic.inner

abbrev Closed_Stmt : Prop :=
  ∀ {P Y : Type} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Y]
    {d : Loop} {e : OpenPartialHomeomorph E E} {a ρ : ℝ}
    (j : C(P × Circle,E)) {b : Y → E},
    RudolphTube.Tube d e ρ → 0 < a → a < ρ → Continuous b → IsClosed (Domain j e a b)

/-- Use the indexing, same cuts, integral time and actual attaching circles.
All and only terminal slots are included. No trim inclusion is an input. -/
abbrev Actual_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    [T2Space (Slice Z A h)] {w : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {V : ∀ i, Cut (D := D) G.D i w}
    {S : Set (Slice Z A h)} {l : Fin m → C(Circle,Slice Z A h)}
    {δ : Slot G.D → C(Circle,↥(trim V))} {u : Space δ ≃ₜ Space δ} {time : ℤ},
    0 < m → IsClosed S → IsCompact (trim V) → Globe S l →
    (∀ k c, seam (V (G.label.root k).val) RudolphBookCyclic.inner c = l k) →
    (∀ z : ℤ, ∀ y ∈ S, w.act z y = y) →
    Oriented (L := G.D) (fun j c side => seam (V j) (RudolphRings.rim side) c) δ →
    Acts δ (w.act time) u →
    ∃ (inc : S ⊆ trim V) (_ : CompactSpace ↥S) (t : Fin m → Slot G.D)
      (γ : Fin m → C(Circle,↥S)) (e : C(Space γ, Space δ)) (F : C(Space γ,R)),
      Function.Injective t ∧ (∀ j, (t j).1 = (G.label.root j).val ∧ (t j).2.2 = true) ∧
      (∀ b, b ∈ range t ↔ G.D.root b.1 = b.1 ∧ b.2.2 = true) ∧
      (∀ b z, (δ b z).val ∈ S ↔ b ∈ range t) ∧
      (∀ j z, (γ j z).val = l j z) ∧ Function.Injective e ∧
      (∀ x, e (base γ x) = base δ (Set.inclusion inc x)) ∧
      (∀ j z, e (disk γ j z) = disk δ (t j) z) ∧ (∀ x, u (e x) = e x) ∧
      Cover F (Homeomorph.refl _) ∧ ∀ j, Germ F .one (disk γ j)

end Frontier.RudolphTerminal10
end
