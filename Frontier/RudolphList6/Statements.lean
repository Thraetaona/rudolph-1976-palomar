module

public import Frontier.RudolphSurvey6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphList6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}

/-- A choice at the off-center places can be made before the orbit
representatives are chosen. It has no effect on the cap charts. -/
abbrev Choice (Z : Type) := Z → ℕ → ℝ

structure Roster (D : Capped i a v A P) (I : Index D.w) where
  row : ∀ u, Places D.w (I.root u)
  b : ∀ u, Fin (row u).count → Branch (row u).n
  period : ∀ u j, (b u j).d = minimalPeriod D.w ((row u).point j)
  discs : ∀ u j k, (row u).point j = disk D.γ k zero → ∀ z,
    D.w^[(b u j).d] (disk D.γ k z) = disk D.γ k (rotate (cis (b u j).angle) z)

def Uses {D : Capped i a v A P} {I : Index D.w} (R : Roster D I) (θ : Choice (Space D.γ)) :=
  ∀ u j, (∀ k, (R.row u).point j ≠ disk D.γ k zero) →
    let t := θ ((R.row u).point j) (R.b u j).e
    IsPrimitiveRoot (inverseTurn t) (R.b u j).e → (R.b u j).angle = t

abbrev Roster_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} [T1Space Y]
    (D : Capped i a v A P), 0 < s → (exceptional D.w).Finite →
    Nonempty (Index D.w) ∧
    ∀ (I : Index D.w) (θ : Choice (Space D.γ)), ∃ R : Roster D I, Uses R θ

abbrev Exponent_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P)
    (I : Index D.w) (R : Roster D I) (u : Fin I.m),
    (R.row u).n ∣ s*p ∧ ∀ j, ((R.b u j).d = 1 ↔ D.w ((R.row u).point j) = (R.row u).point j)

end Frontier.RudolphList6
end
