module

public import Frontier.RudolphCaps5Mount.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Atlas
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

open Frontier.RudolphEichlerDivisors Frontier.RudolphCaps5Mount
variable {A : Set Y} {m : ℕ} {C : Fin m → Atlas}

abbrev Marks (C : Fin m → Atlas) := Σ j, Fin (C j).count

/-- An orbit marking of invariant components. Each marked orbit occurs
once, and branch orbits are marked. A cap needs only the circle multiplier
of its first return, not a preferred real lift. -/
structure Marking (D : Capped i a v A P) (C : Fin m → Atlas) where
  point : Marks C → Space D.γ
  length : ∀ b, ((C b.1).place b.2).d = Function.minimalPeriod D.w (point b)
  distinct : ∀ x y k, D.w^[k] (point x) = point y → x = y
  branch : ∀ x, Joined x (D.w x) →
    (∃ k : ℕ, D.w^[k] x = x ∧ ∃ y, Joined x y ∧ D.w^[k] y ≠ y) →
    ∃ b k, D.w^[k] (point b) = x
  cap : ∀ b j, point b = disk D.γ j zero → ∀ z,
    D.w^[((C b.1).place b.2).d] (disk D.γ j z) =
      disk D.γ j (rotate (cis ((C b.1).place b.2).angle) z)

abbrev Moved_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P), ∀ x, ∃ y, Joined x y ∧ D.w y ≠ y

abbrev Atlas_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y} (D : Capped i a v A P) {m : ℕ} {C : Fin m → Atlas}, Marking D C →
    ∀ {H : Type} [AddCommGroup H] [Module ℝ H] {J : H ≃ₗ[ℝ] H} {U : Module.End ℝ H},
      Action (fun j => (C j).curve) J U →
    ∃ C' : Fin m → Atlas,
      (∀ j, (C' j).n = (C j).n ∧ (C' j).genus = (C j).genus ∧ (C' j).count = (C j).count) ∧
      let L := fun j => (C' j).curve
      Nonempty (Action L J U) ∧
      ∃ e : (Σ j, FixedPlace (L j)) ≃ Center P, ∀ b,
        ((L b.1).place b.2.val).angle = RudolphEichler.turn P (e b)

end
end Frontier.RudolphCaps5Atlas
