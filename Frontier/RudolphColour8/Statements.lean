module

public import Frontier.RudolphStar8.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphColour8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphStar8 Frontier.RudolphGluing8
variable {ι : Type}

def half : I := ⟨1/2,by constructor <;> norm_num⟩

abbrev Along_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] {U V : Set X} {a : X → ι} {i : ι} {e : Edge X},
    (∀ t : I, (t:ℝ) < 1 → e t ∈ U) → (∀ t : I, 0 < (t:ℝ) → e t ∈ V) →
    a (e half) = i → e 0 ∉ V → e 1 ∉ U → Along U V a i e

/-- The cover need only be disjoint inside a double star. -/
abbrev Colour_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] [Nonempty ι]
    (U V : Set X) (S : ι → Set X), (∀ i, IsClosed (S i)) →
    (∀ x ∈ U, x ∈ V → ∃! i, x ∈ S i) →
    ∃ a : X → ι, Constant U V a ∧ ∀ x ∈ U, x ∈ V → ∀ i, x ∈ S i → a x = i

end Frontier.RudolphColour8
end
