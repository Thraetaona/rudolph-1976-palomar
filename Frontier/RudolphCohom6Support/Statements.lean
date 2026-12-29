module

public import Frontier.RudolphCohom6Restrict.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Support

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Filter Frontier.RudolphLocal5

def away (μ : TwistedChains X ℝ 3) (K : Set X) (φ : SingularSimplex X 2 → ℝ) : Prop :=
  ∃ w, (EdgeTwist.trivial X ℝ).cap (show 2 + 1 = 3 from rfl) φ μ -
    chainBoundary X ℝ 1 w ∈ twistedWithin ℝ Kᶜ 1

abbrev Support_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    Thick X → ∀ μ : TwistedChains X ℝ 3, chainBoundary X ℝ 2 μ = 0 →
    (∀ x, IsLocalGenerator ∅ x μ) → ∀ K : Set X, IsCompact K →
    ∀ φ, (EdgeTwist.trivial X ℝ).coboundary 2 φ = 0 → away μ K φ →
    ∀ {S : Type} [TopologicalSpace S] (i : C(S,X)), (∀ x, i x ∈ K) →
      ∃ g, (EdgeTwist.trivial S ℝ).coboundary 1 g = fun a => φ (i.comp a)

abbrev Dual_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    Thick X → ∀ μ : TwistedChains X ℝ 3, chainBoundary X ℝ 2 μ = 0 →
    (∀ x, IsLocalGenerator ∅ x μ) → ∀ K : Set X, IsCompact K →
    ∀ z : TwistedChains X ℝ 1, chainBoundary X ℝ 0 z = 0 → z ∈ twistedWithin ℝ Kᶜ 1 →
      ∃ φ, (EdgeTwist.trivial X ℝ).coboundary 2 φ = 0 ∧
        (∃ w, (EdgeTwist.trivial X ℝ).cap (show 2 + 1 = 3 from rfl) φ μ - z =
          chainBoundary X ℝ 1 w) ∧
        ∀ {S : Type} [TopologicalSpace S] (i : C(S,X)), (∀ x, i x ∈ K) →
          ∃ g, (EdgeTwist.trivial S ℝ).coboundary 1 g = fun a => φ (i.comp a)

end Frontier.RudolphCohom6Support
end
