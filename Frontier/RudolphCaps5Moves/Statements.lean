module

public import Frontier.RudolphCaps5Arcs.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Moves
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

open Frontier.RudolphCaps5Arcs Frontier.RudolphTowers Frontier.RudolphEnds4

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {i : C(Y,X)} {p n : ℕ} {L : Forest n} {v : Y ≃ₜ Y}

abbrev Rims (L : Forest n) (X : Type) [TopologicalSpace X] :=
  ∀ j, Fin (L.copies j) → Bool → C(Circle,X)

abbrev Keys (i : C(Y,X)) (a : Rims L X) :=
  Σ j, Σ c : Fin (L.copies j), Σ d : Bool, Part i (a j c d)

structure Charts (p : ℕ) (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y) (m : ℕ) where
  param : Keys i a → C(Circle,Y)
  coord : ∀ k, Param p k.2.2.1 k.2.2.2 (param k)
  next : Keys i a → Keys i a
  delta : Keys i a → Circle
  node : ∀ k, (next k).1 = k.1
  shift : ∀ k z, v (param k z) = param (next k) (delta k * z)
  closed : ∀ k, next k = k ↔ Hit v k.2.2.2
  period : ∀ k, next^[m] k = k

/-- Every lifted rim of every node, including those moving among the copies. -/
abbrev Moves_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i : C(Y,X)} {p n m : ℕ} {L : Forest n} {v : Y ≃ₜ Y} {a : Rims L X},
    0 < p → IsCoveringMap i →
    (∀ j c d c' d' z w, a j c d z = a j c' d' w → c = c' ∧ d = d') →
    (∀ j c d, ∃ step, Nonempty (Circles i (a j c d) p step)) →
    (∀ j c d, ∃ c' q, ∀ y z, i y = a j c d z → i (v y) = a j c' d (q * z)) →
    (∀ j c d, ∀ y ∈ i ⁻¹' range (a j c d), v^[m] y = y) →
    Nonempty (Charts p i a v m)

abbrev Centers_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n m : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q},
    IsCoveringMap i → (∀ j c d, Function.Injective (a j c d)) →
    (∀ j ∈ returning L f l, ∀ c d,
      MapsTo v (i ⁻¹' range (a j c d)) (i ⁻¹' range (a j c d))) →
    (∀ j c d, Avoids v (i ⁻¹' range (a j c d)) (j ∈ returning L f l)) →
    Agrees (L := L) i a v P →
    ∀ h : Charts p i a v m,
    ∃ e : Center P ≃ {k // h.next k = k}, ∀ x,
      h.delta (e x).val = cis (RudolphEichler.turn P x) ∧
      (e x).val.1 = x.1.val ∧ (e x).val.2.2.1 = x.2.2.1

end
end Frontier.RudolphCaps5Moves
