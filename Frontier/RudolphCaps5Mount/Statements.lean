module

public import Frontier.RudolphCaps5Moves.Proofs
public import Frontier.RudolphCaps5Glue.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Mount
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

open Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue
  Frontier.RudolphTowers Frontier.RudolphEnds4

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}

/-- Closed disks are attached along all lifted rim components with signed
parameters. The chart on the interior of each disk uses its complex orientation. -/
structure Capped (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y)
    (A : Set Y) (P : Points L f l p s r T Q) where
  frames : Charts p i a v (s*p)
  finite : Finite (Keys i a)
  γ : Keys i a → C(Circle,↥A)
  rim : ∀ k z, (γ k z).val = frames.param k z
  w : Space γ ≃ₜ Space γ
  onBase : ∀ y : A, ∃ z : A, w (base γ y) = base γ z ∧ z.val = v y.val
  discs : ∀ k z, w (disk γ k z) = disk γ (frames.next k) (rotate (frames.delta k) z)
  order : ∀ x, w^[s*p] x = x
  fixed : Center P ≃ {x // w x = x}
  location : ∀ t, ∃ k : Keys i a, k.1 = t.1.val ∧ k.2.2.1 = t.2.2.1 ∧
    (fixed t).val = disk γ k zero ∧ cis (RudolphEichler.turn P t) ≠ 1 ∧
    ∀ z, w (disk γ k z) = disk γ k (rotate (cis (RudolphEichler.turn P t)) z)

abbrev Mount_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q},
    0 < s → IsCoveringMap i → (∀ j c d, Function.Injective (a j c d)) →
    (∀ j c d, Finite (Fiber i (a j c d))) →
    (∀ j ∈ returning L f l, ∀ c d,
      MapsTo v (i ⁻¹' range (a j c d)) (i ⁻¹' range (a j c d))) →
    (∀ j c d, Avoids v (i ⁻¹' range (a j c d)) (j ∈ returning L f l)) →
    Agrees (L := L) i a v P → Charts p i a v (s*p) →
    ∀ A : Set Y, (∀ j c d, i ⁻¹' range (a j c d) ⊆ A) → MapsTo v A A →
    (∀ y ∈ A, v^[s*p] y = y ∧ v y ≠ y) → Nonempty (Capped i a v A P)

abbrev Tangent_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P), ∀ t, ∃ g : Core → Space D.γ,
      IsOpenEmbedding g ∧ g zero = (D.fixed t).val ∧
      ∀ z, D.w (g z) = g (rotate (cis (RudolphEichler.turn P t)) z)

end
end Frontier.RudolphCaps5Mount
