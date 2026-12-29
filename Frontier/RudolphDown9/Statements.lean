module

public import Frontier.RudolphBranch9.Proofs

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

namespace Frontier.RudolphDown9
open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Mount
  Frontier.RudolphPower9 Frontier.RudolphExtend9 Frontier.RudolphBranch9
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphBookAnnuli
  Frontier.RudolphCohom6Collar

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {L : Forest n}

abbrev Slot (L : Forest n) := Σ j, Fin (L.copies j) × Bool

def slot {i : C(Y,X)} {a : Rims L X} (b : Keys i a) : Slot L := ⟨b.1,b.2.1,b.2.2.1⟩

def project (i : C(Y,X)) (A : Set X) : C(↥(i ⁻¹' A),↥A) :=
  ⟨A.restrictPreimage i, i.continuous.restrictPreimage⟩

/-- Increasing complex angle at a child uses the inverse longitude. -/
def Oriented (a : Rims L X) {A : Set X} (δ : Slot L → C(Circle,↥A)) :=
  ∀ k z, (δ k z).val = a k.1 k.2.1 k.2.2 (longitude k.2.2 z)

abbrev Rim_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n : ℕ} {L : Forest n} {A : Set X}
    (a : Rims L X), (∀ j c d, range (a j c d) ⊆ A) →
      ∃ δ : Slot L → C(Circle,↥A), Oriented a δ

abbrev Down_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q} {A : Set X},
    IsCoveringMap i → Function.Surjective i → (∀ j c d, Function.Injective (a j c d)) →
    ∀ (D : Capped i a v (i ⁻¹' A) P), Collar (i ⁻¹' A) D.γ →
    ∀ {δ : Slot L → C(Circle,↥A)}, Oriented a δ →
      Along D.γ δ p (project i A) slot ∧
      Function.Injective (fun y : Slot L × Circle => δ y.1 y.2)

end Frontier.RudolphDown9
end
