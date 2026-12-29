module

public import Frontier.RudolphSense8D.Proofs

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
namespace Frontier.RudolphSense8E

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphTowers Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphCaps5Actual Frontier.RudolphFlight

variable {A : Set X} {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

/-- Any finite oriented subdivision is permitted for every longitude.
The sign is positive on the parent disk and negative on the child disk,
in the longitude coordinate of Cut.circles. -/
def ends (V : ∀ j, Cut D j R) (w : ∀ j, Fin (D.copies j) → C₁ Circle) :=
  ∑ j, ∑ a, (push₁ (seam (V j) RudolphBookCyclic.inner a) (w j a) -
    push₁ (seam (V j) outerRim a) (w j a))

abbrev Cylinders_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ j, Cut D j R), (∃ j, 0 < D.copies j) → (trim V)ᶜ.Nonempty ∧
    (∀ j a z r, (V j).circles (a,z,r) ∉ interior (trim V)) ∧
    ∀ w : ∀ j, Fin (D.copies j) → C₁ Circle, (∀ j a, boundary1 (w j a) = 0) →
      ∃ b : C₂ ↥((interior (trim V))ᶜ : Set (Slice Z A h)),
        push₁ (inc (interior (trim V))ᶜ) (boundary2 b) = ends V w

end Frontier.RudolphSense8E
end
