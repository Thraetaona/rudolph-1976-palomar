module

public import Frontier.RudolphClose7.Proofs
public import Frontier.RudolphActual7.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphRetain7

open Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphClose7
def Patched {A : Set X} {γ : B → C(Circle,↥A)} (C : Patch A γ) (c : C₂ X)
    (d : C₂ (Space γ)) : Prop :=
  let _ : TopologicalSpace B := ⊥
  ∃ F : C(B × Core,Space γ), (∀ b z, F (b,z) = disk γ b z) ∧
    Surgery C.U Aᶜ C.f F c d

def Retained {A : Set X} {γ : B → C(Circle,↥A)} (C : Patch A γ) (y : C₂ X)
    (d : C₂ (Space γ)) : Prop :=
  Patched C y d ∧ (∀ a : A, Common C.f y d ⟨a.val,C.sub a.property⟩) ∧
    Thick (Space γ × Circle) ∧ Essential d ∧
      ∀ c : Coordinates, Matches c → ∀ x, IsLocalGenerator ∅ x
        (mapCoeffs (Int.castRingHom ℝ) 3 (sweep c d))

abbrev Retain_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Finite B]
    {A : Set X} {γ : B → C(Circle,↥A)} (C : Patch A γ), IsClosed A → Thick (X × Circle) →
    ∀ {y : C₂ X} {d : C₂ (Space γ)}, Essential y → boundary2 d = 0 → Patched C y d →
      Retained C y d

abbrev Evaluate_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [Finite B]
    {A : Set X} {γ : B → C(Circle,↥A)} (C : Patch A γ), IsClosed A → ∀ (c : C₂ X), boundary2 c = 0 →
      ∃ d : C₂ (Space γ), boundary2 d = 0 ∧ Patched C c d ∧
        ∀ (b : LinearMap.BilinForm ℝ (H1 ℝ X)) (q : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))),
        reads c b → reads d q →
        ∀ x : H1 ℝ (Space γ), ∃ u ∈ vanishing Aᶜ, pull ℝ (inc A) u = pull ℝ (attach γ) x ∧
          ∀ y : H1 ℝ (Space γ), ∃ v ∈ vanishing Aᶜ, pull ℝ (inc A) v = pull ℝ (attach γ) y ∧
            q x y = b u v


end Frontier.RudolphRetain7
end
