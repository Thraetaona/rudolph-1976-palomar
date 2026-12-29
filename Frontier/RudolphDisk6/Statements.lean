module

public import Frontier.RudolphTest6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphDisk6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}

def RegularAt {Z : Type} [TopologicalSpace Z] (w : Z ≃ₜ Z) (x : Z) : Prop :=
  ∀ t : ℕ, w^[t] x = x → ∀ y, Joined x y → w^[t] y = y

def Clock {Z : Type} [TopologicalSpace Z] (w : Z ≃ₜ Z) (x : Z) (N : ℕ) : Prop :=
  ∀ t : ℕ, (∀ y, Joined x y → w^[t] y = y) ↔ N ∣ t

abbrev Rotation_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P) (k : Keys i a) (t : ℕ),
    ∃ q : Circle, ∀ z, D.w^[t] (disk D.γ k z) = disk D.γ (D.frames.next^[t] k) (rotate q z)

abbrev Local_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P) (k : Keys i a) (N : ℕ),
    1 < N → Clock D.w (disk D.γ k zero) N →
    {x | ¬ RegularAt D.w x ∧ Joined (disk D.γ k zero) x}.Finite →
    ∃ b : Branch N, b.d = minimalPeriod D.w (disk D.γ k zero) ∧
      (∀ z, D.w^[b.d] (disk D.γ k z) = disk D.γ k (rotate (cis b.angle) z)) ∧
      ∀ z, z ≠ zero → minimalPeriod D.w (disk D.γ k z) = N

end Frontier.RudolphDisk6
end
