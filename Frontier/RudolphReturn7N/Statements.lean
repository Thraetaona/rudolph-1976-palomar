module

public import Frontier.RudolphReturn7M.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7N
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology Filter
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

open Frontier.RudolphSplit6 Frontier.RudolphList6 Frontier.RudolphReturn7J
open Frontier.RudolphReturn7L
open Frontier.RudolphReturn7M Frontier.RudolphCohom6Collar
variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}


def sense (b : Bool) (q : Circle) := if b then q else q⁻¹

def Geometric (D : Capped i a v A P) : Prop :=
  ∃ μ : Space D.γ → Circle,
    (∀ x ∈ exceptional D.w, (∀ k, x ≠ disk D.γ k zero) →
      μ x ≠ 1 ∧ TurnsAt D.w x (μ x)) ∧
    ∀ ε : Space D.γ → Bool, ∃ θ : Choice (Space D.γ), ∀ (I : Index D.w) (R : Roster D I),
      Uses R θ → ∀ u j,
        let x := (R.row u).point j
        let b := R.b u j
        (∀ k, x ≠ disk D.γ k zero) →
        (RegularAt D.w x → b.e = 1 ∧ cis b.angle = 1) ∧
        (¬ RegularAt D.w x →
          cis b.angle = sense (ε x) (μ x) ∧ TurnsAt D.w x (cis b.angle))

abbrev Geometry_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set X} {g : X → X}

    [T2Space Y] (D : Capped i a v (i ⁻¹' A) P),
    IsCoveringMap i → Semiconj i v g → (∀ k : ℕ, Polar A (g^[k])) →
    Collar (i ⁻¹' A) D.γ → (exceptional D.w).Finite → Geometric D

abbrev Reverse_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] {w : Z ≃ₜ Z} {x : Z} {q : Circle},
    TurnsAt w x q → ∀ b, TurnsAt w x (sense b q)

end Frontier.RudolphReturn7N
end
