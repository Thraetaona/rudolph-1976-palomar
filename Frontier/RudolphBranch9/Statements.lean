module

public import Frontier.RudolphExtend9.Proofs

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

namespace Frontier.RudolphBranch9
open Frontier.RudolphPower9 Frontier.RudolphExtend9

abbrev Branch_Stmt : Prop :=
  ∀ {S T B C₀ : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TopologicalSpace T] [T2Space T] [Finite B]
    {γ : B → C(Circle,S)} {δ : C₀ → C(Circle,T)} {p : ℕ}
    {i : C(S,T)} {j : B → C₀}, Along γ δ p i j →
      ∃ f : C(Space γ, Space δ), Extends γ δ p i j f ∧ Function.Surjective f ∧
        IsOpenMap f ∧ (∀ y, (f ⁻¹' {y}).Finite) ∧ IsCoveringMapOn f (Branch δ)ᶜ ∧
        f ⁻¹' Branch δ = Branch γ

end Frontier.RudolphBranch9
end
