module

public import Frontier.RudolphCohom6Chain.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Cup

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar
open Frontier.RudolphCohom6Disks
open Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Identify

def Pairing {A : Set X} {γ : B → C(Circle,↥A)} (C : Collar A γ) (c : C₂ X)
    (d : C₂ (Space γ)) : Prop :=
  let _ : TopologicalSpace B := ⊥
  ∃ F : C(B × Disc,Space γ), (∀ b z, F (b,z) = fill γ b z) ∧
    CutCycle C.U Aᶜ ((attach γ).comp C.r) F c d

abbrev Evaluate_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [Finite B]
    {A : Set X} {γ : B → C(Circle,↥A)} (C : Collar A γ) (c : C₂ X), boundary2 c = 0 →
      ∃ d : C₂ (Space γ), boundary2 d = 0 ∧ Pairing C c d ∧
        ∀ (b : LinearMap.BilinForm ℝ (H1 ℝ X)) (q : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))),
        reads c b → reads d q →
        ∀ x : H1 ℝ (Space γ), ∃ u ∈ vanishing Aᶜ, pull ℝ (inc A) u = pull ℝ (attach γ) x ∧
          ∀ y : H1 ℝ (Space γ), ∃ v ∈ vanishing Aᶜ, pull ℝ (inc A) v = pull ℝ (attach γ) y ∧
            q x y = b u v

abbrev Cup_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q} {A : Set Y}
    (D : Capped i a v A P) (C : RudolphCohom6Collar.Collar A D.γ),
    ∀ {c : Coordinates}, Matches c → Thick (Y × Circle) → ∀ y : C₂ Y, boundary2 y = 0 →
    (∀ x, ¬ IsRelNull ∅ {x} (sweep c y)) → ∀ b : LinearMap.BilinForm ℝ (H1 ℝ Y),
    reads y b → ∀ (ω : LinearMap.BilinForm ℝ (Page b (vanishing A))) (t : Module.End ℝ (Page b (vanishing A))),
      Descends b (vanishing A) (pull ℝ (⟨v,v.continuous⟩ : C(Y,Y))) ω t →
      ∃ e : Page b (vanishing A) ≃ₗ[ℝ] H1 ℝ (RudolphCaps5Glue.Space D.γ),
        (∀ x : b.orthogonal (vanishing A),
          pull ℝ (attach D.γ) (e (projection b _ x)) = pull ℝ (inc A) x.val) ∧
        (∀ x, e (t x) = pull ℝ (⟨D.w,D.w.continuous⟩ : C(RudolphCaps5Glue.Space D.γ,_)) (e x)) ∧
        ∃ d : C₂ (Space D.γ), boundary2 d = 0 ∧ Pairing C y d ∧
          reads d (LinearMap.BilinForm.congr e ω)

end Frontier.RudolphCohom6Cup
end
