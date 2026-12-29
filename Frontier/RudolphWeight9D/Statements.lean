module

public import Frontier.RudolphWeight9C.Proofs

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
namespace Frontier.RudolphWeight9D
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9C Frontier.RudolphCaps5Arcs
  Frontier.RudolphPhase Frontier.RudolphMonodromy Frontier.RudolphTogether Frontier.RudolphSpace Frontier.RudolphFlight
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G]


abbrev Free_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {A : Set X} {F : Motion ↥A} {x : X} {W : FiberBundleCore X X G}
    {k : W.TotalSpace → ℝ} {l : G →+ ℤ} {u : G}
    (R : Return F W k l u x) (y : Slice W A k), Function.Injective (fun g => action0 R g y)

/-- Exact one-turn transfer. The sign on each individual disk is applied later. -/
abbrev Edge_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {i : C(Y,X)} {T : G → C(Y,Y)}, Principal i T →
    (∀ y, Function.Injective (fun g => T g y)) → ∀ L : Lifts i T,
    ∀ {a : C(Circle,X)} [Fintype (Part i a)], Function.Injective a → ∀ {p : ℕ}, 0 < p →
    ∀ (s : Bool) (f : Part i a → C(Circle,Y)), (∀ h, Param p s h (f h)) →
      L.edge (push₁ a loop) = ∑ h, push₁ (f h) (arcs p s)

end Frontier.RudolphWeight9D
end
