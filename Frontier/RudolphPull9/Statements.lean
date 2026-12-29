module

public import Frontier.RudolphAction9.Proofs
public import Frontier.RudolphLabels9F.Proofs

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

namespace Frontier.RudolphPull9
open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Mount
  Frontier.RudolphPower9 Frontier.RudolphExtend9 Frontier.RudolphBranch9
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphBookAnnuli
  Frontier.RudolphCohom6Collar
open Frontier.RudolphDown9

open Frontier.RudolphLabels9 Frontier.RudolphBridge8 Frontier.RudolphTiles8Sphere
abbrev Pull_Stmt : Prop :=
  ∀ {S T B C₀ : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TopologicalSpace T] [T2Space T] [Finite B]
    {γ : B → C(Circle,S)} {δ : C₀ → C(Circle,T)} {p : ℕ} (_ : 0 < p)
    {i : C(S,T)} {j : B → C₀} {π : C(Space γ,Space δ)},
    Extends γ δ p i j π → Function.Surjective π → (∀ y, (π ⁻¹' {y}).Finite) →
    IsCoveringMapOn π (Branch δ)ᶜ →
    ∀ {w : Space γ ≃ₜ Space γ} {u : Space δ ≃ₜ Space δ}, Function.Semiconj π w u →
    ∀ {F : C(Space δ,OnePoint ℂ)}, Cover F u →
    (∀ k, ∃ c, Germ F c (disk δ k)) →
    Cover (F.comp π) w ∧ (∀ b, ∃ c, Germ (F.comp π) c (disk γ b))

end Frontier.RudolphPull9
end
