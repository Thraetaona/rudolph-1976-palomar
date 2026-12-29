module

public import Frontier.RudolphDown9.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
open scoped Classical

namespace Frontier.RudolphAction9
open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Mount
  Frontier.RudolphPower9 Frontier.RudolphExtend9 Frontier.RudolphBranch9
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphBookAnnuli
  Frontier.RudolphCohom6Collar
open Frontier.RudolphDown9

def Acts {X B : Type} [TopologicalSpace X] {A : Set X} (δ : B → C(Circle,↥A))
    (g : X → X) (u : Space δ ≃ₜ Space δ) :=
  (∀ x : A, ∃ y : A, u (base δ x) = base δ y ∧ y.val = g x.val) ∧
  ∀ k k' q, (∀ z, g (δ k z).val = (δ k' (q*z)).val) →
    ∀ z, u (disk δ k z) = disk δ k' (rotate q z)

abbrev Action_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q} {A : Set X},
    0 < s → IsCoveringMap i → Function.Surjective i → (∀ j c d, Function.Injective (a j c d)) →
    ∀ (D : Capped i a v (i ⁻¹' A) P), Collar (i ⁻¹' A) D.γ →
    ∀ {δ : Slot L → C(Circle,↥A)}, Oriented a δ →
    ∀ {g : X ≃ₜ X}, (∀ y, i (v y) = g (i y)) →
    ∀ {π : C(Space D.γ, Space δ)}, Extends D.γ δ p (project i A) slot π →
      Function.Surjective π →
      ∃ u : Space δ ≃ₜ Space δ, Acts δ g u ∧ Function.Semiconj π D.w u ∧
        (∀ b z, u (disk δ (slot b) z) =
          disk δ (slot (D.frames.next b)) (rotate (D.frames.delta b ^ p) z)) ∧
        ∀ x, u^[s*p] x = x

end Frontier.RudolphAction9
end
