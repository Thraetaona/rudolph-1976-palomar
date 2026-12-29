module

public import Frontier.RudolphMarked5.Proofs
public import Frontier.RudolphSeparate5.Proofs
public import Frontier.RudolphCaps5Open.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphPeriod5

open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas Frontier.RudolphCaps5Glue
  Frontier.RudolphEichlerDivisors Frontier.RudolphPlaces Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphTowers Frontier.RudolphAtlas4
open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction Frontier.RudolphModel5 Frontier.RudolphEichler Frontier.RudolphPhase Frontier.RudolphRimAction Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Open Frontier.RudolphMarked5 Frontier.RudolphXHodge

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {B : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}

def Resolved (i : C(Y,X)) (a : Rims B X) (v : Y ≃ₜ Y) (c : C₂ Y)
    (A : Set X) (P : Points B f l p s r T Q) : Prop :=
  let U := i ⁻¹' A
  ∃ (D : Capped i a v U P) (b : LinearMap.BilinForm ℝ (H1 ℝ Y)),
    reads c b ∧ b.Nondegenerate ∧ vanishing U ≤ b.orthogonal (vanishing U) ∧
    seams b U = vanishing U ∧
    let H := Page b (vanishing U)
    FiniteDimensional ℝ H ∧
    ∃ (ω : LinearMap.BilinForm ℝ H) (t : Module.End ℝ H),
      Descends b (vanishing U) (pull ℝ (⟨v,v.continuous⟩ : C(Y,Y))) ω t ∧
      ω.Nondegenerate ∧ (∀ x y, ω x y = -ω y x) ∧
      (∀ x y, ω (t x) (t y) = ω x y) ∧ t^(s*p) = 1 ∧
      (∃ M : Submodule ℝ H, ω.orthogonal M = M ∧ ∀ x ∈ M, t x ∈ M) ∧
      (∀ J : H ≃ₗ[ℝ] H, Compatible ω J t →
        signed J t = 0 ∧ ∀ (m : ℕ) (C : Fin m → Atlas), Marking D C →
          Action (fun j => (C j).curve) J t → Compare i a v c P)

abbrev Resolve_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {B : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims B X} {v : Y ≃ₜ Y} {P : Points B f l p s r T Q}
    {c : C₂ Y} {L : Submodule ℝ (H1 ℝ Y)} {A : Set X},
    Two A → IsCoveringMap i → boundary2 c = 0 → Report i a v c L P →
    Capped i a v (i ⁻¹' A) P → Resolved i a v c A P

abbrev Iso_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {i : C(Y,X)}
    {A : Set X} {c : C₂ Y} {b : LinearMap.BilinForm ℝ (H1 ℝ Y)},
    Two A → IsCoveringMap i → boundary2 c = 0 → reads c b →
    seams b (i ⁻¹' A) = vanishing (i ⁻¹' A)

end Frontier.RudolphPeriod5
end
