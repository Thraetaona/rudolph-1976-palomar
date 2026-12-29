module

public import Frontier.RudolphSense8E.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8F

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphTowers Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphCaps5Actual Frontier.RudolphFlight

variable {A : Set X} {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphSense8B Frontier.RudolphSense8E Frontier.RudolphActual7
open Frontier.RudolphCohom6Disks

def face {A : Set Y} (γ : B → C(Circle,↥A)) (b : B) : C(Disc,Space γ) :=
  ⟨RudolphCaps5Glue.fill γ b, ((glued γ).2.2.1 b).2.1⟩

def capped {A : Set Y} [Fintype B] (γ : B → C(Circle,↥A)) (u : C₂ ↥A)
    (v : B → C₂ Disc) : C₂ (Space γ) :=
  push₂ (attach γ) u + ∑ b, push₂ (face γ b) (v b)

abbrev Disks_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [Fintype B] {A : Set Y}
    {γ : B → C(Circle,↥A)}, Banded A γ →
    ∀ (u : C₂ ↥A) (v : B → C₂ Disc) (r : C₂ (Space γ)),
    (∃ g, r - capped γ u v = boundary3 g) →
    Off ((base γ) '' {x | x.val ∈ interior A}) r (push₂ (attach γ) u)

/-- On the actual returned cuts, for any finite signed rim subdivisions and
arbitrary cap chains. No condition on the action on unmarked triangles,
or on the number, genus or orientation of the components. -/
abbrev Cuts_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ j, Cut D j R), (∃ j, 0 < D.copies j) →
    ∀ {Y G B : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [PathConnectedSpace (Slice Z A h)] [AddGroup G] [Finite G] [Fintype B]
      {p : C(Y,Slice Z A h)} {T : G → C(Y,Y)}, Principal p T → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a : C₂ (Slice Z A h)), boundary2 a = 0 → Essential (L.tri a) →
    let U := p ⁻¹' trim V
    ∀ {γ : B → C(Circle,↥U)}, Banded U γ →
    ∀ (_C : Collar U γ) (J : Patch U γ)
      {d : C₂ (Space γ)} {ω : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))} (_M : Blocks d ω),
      boundary2 d = 0 → Retained J (L.tri a) d →
    ∀ (w : ∀ j, Fin (D.copies j) → C₁ Circle) (u : C₂ ↥U) (v : B → C₂ Disc),
      (∀ j c, boundary1 (w j c) = 0) →
      push₁ (inc U) (boundary2 u) = -L.edge (ends V w) →
    ∀ r : C₂ (Space γ), boundary2 r = 0 → (∃ g, r - capped γ u v = boundary3 g) →
      ∃ m k : ℤ, k ≠ 0 ∧ ∀ z t : closed ℝ (Space γ), m • cup z t d = k • cup z t r

end Frontier.RudolphSense8F
end
