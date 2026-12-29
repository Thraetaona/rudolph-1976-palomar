module

public import Frontier.RudolphSense8G.Proofs
public import Frontier.RudolphBridge8.Proofs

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
namespace Frontier.RudolphAngle8



variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphTowers Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphCaps5Actual Frontier.RudolphFlight

variable {A : Set X} {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphSense8B Frontier.RudolphSense8E Frontier.RudolphActual7
open Frontier.RudolphCohom6Disks


open Frontier.RudolphSense8F Frontier.RudolphBridge8 Frontier.RudolphMesh8
abbrev Geometry_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ j, Cut D j R), (∃ j, 0 < D.copies j) →
    ∀ {Y G B₀ : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [PathConnectedSpace (Slice Z A h)] [AddGroup G] [Finite G] [Fintype B₀]
      {p : C(Y,Slice Z A h)} {T : G → C(Y,Y)}, Principal p T → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a : C₂ (Slice Z A h)), boundary2 a = 0 → Essential (L.tri a) →
    let U := p ⁻¹' trim V
    ∀ {γ : B₀ → C(Circle,↥U)}, Banded U γ →
    ∀ (_C : Collar U γ) (J : Patch U γ)
      {d : C₂ (Space γ)} {ω : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))} (_M : Blocks d ω),
      boundary2 d = 0 → Retained J (L.tri a) d →
    ∀ {α : Type} {θ : α → ℝ} {w : Space γ ≃ₜ Space γ},
    ¬ Mesh d (⟨w,w.continuous⟩ : C(Space γ,_)) θ →
    ∀ [CompactSpace (Space γ)] [T2Space (Space γ)]
      (f : C(Space γ, OnePoint ℂ)), Cover f w →
    ∃ (ι : Type) (_ : Fintype ι) (A B perm : Equiv.Perm ι) (pos neg : ι → Tri (Space γ)),
      Mosaic f w A B perm pos neg ∧ boundary2 (RudolphTile8.cycle pos neg) = 0 ∧
      ∀ (z : ∀ j, Fin (D.copies j) → C₁ Circle) (u : C₂ ↥U) (v : B₀ → C₂ Disc),
        (∀ j c, boundary1 (z j c) = 0) →
        push₁ (inc U) (boundary2 u) = -L.edge (ends V z) →
        (∃ g, RudolphTile8.cycle pos neg - capped γ u v = boundary3 g) →
        ¬ Labels A B perm θ

end Frontier.RudolphAngle8
end
