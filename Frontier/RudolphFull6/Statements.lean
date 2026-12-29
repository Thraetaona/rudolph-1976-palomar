module

public import Frontier.RudolphFrame6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphFull6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
open Frontier.RudolphExamine6 Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X}
open Frontier.RudolphFrame6 Frontier.RudolphFailure6

def Relevant {Z : Type} [TopologicalSpace Z] (w : Z ≃ₜ Z) : Set (ZerothHomotopy Z) :=
  ZerothHomotopy.mk '' exceptional w ∪
    {q | RudolphCohom6Parts.next w q = q ∧ Nontrivial (Coh q)}

def Complete {Z : Type} [TopologicalSpace Z] {w : Z ≃ₜ Z} (I : Index w) : Prop :=
  Set.range (ZerothHomotopy.mk ∘ I.root) = Relevant w

abbrev Complete_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (w : Z ≃ₜ Z), (exceptional w).Finite →
    ∀ (S : Finset (ZerothHomotopy Z)), (∀ q ∉ S, Subsingleton (Coh q)) →
    ∃ I : Index w, Complete I

def Missing (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y) (y : C₂ Y)
    (P : Points L f l p s r T Q) (A : Set X) : Prop :=
  ∃ (D : Capped i a v (i ⁻¹' A) P) (C : Collar (i ⁻¹' A) D.γ) (d : C₂ (Space D.γ))
    (η : LinearMap.BilinForm ℝ (H1 ℝ (Space D.γ))) (B : Blocks d η),
    boundary2 d = 0 ∧ Pairing C y d ∧ reads d η ∧ η.Nondegenerate ∧
    (∀ q, (B.form q).Nondegenerate) ∧ (∀ q ∉ B.finite, Subsingleton (Coh q)) ∧
    (∀ q x z, B.form q (pull ℝ (arrow D.w q) x) (pull ℝ (arrow D.w q) z) =
      B.form (RudolphCohom6Parts.next D.w q) x z) ∧
    (exceptional D.w).Finite ∧
    ∃ I : Index D.w, Complete I ∧
      ∀ θ : Choice (Space D.γ), ∃ R : Roster D I, Uses R θ ∧
        ∀ (H : Balance R) (m : ℕ), IsEmpty (Frame B D.w (fun u => (charts R H u).curve) m)

abbrev Missing_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X},
    Test i a v y P A g → ¬ Compare i a v y P → Split A g → Missing i a v y P A

end Frontier.RudolphFull6
end
