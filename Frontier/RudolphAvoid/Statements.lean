module

public import Frontier.RudolphConvert.Proofs
public import Frontier.RudolphSmooth.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAvoid
open Canon Frontier.RudolphConvert Frontier.RudolphSmooth Frontier.RudolphCapCycle Set
noncomputable section

/-- The part to be removed can be larger than one point. Only transport
in the complement of the prescribed boundary support is required. -/
abbrev Remove_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (K S : Set X), IsCompact K → IsClosed S →
    ∀ z : singularChains X 3, singularBoundary X 2 z ∈ chainsWithin S 2 →
    ∀ x ∉ S, IsNullAway {x} z → (∀ y ∈ K, JoinedIn Sᶜ x y) →
      ∃ u ∈ chainsWithin Kᶜ 3, singularBoundary X 2 u = singularBoundary X 2 z

/-- A retract of an open neighborhood in the round three-sphere has
zero integral second homology if the excluded points can all reach
one puncture while missing the retract. -/
abbrev Escape_Stmt : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] (i : C(Y,↥sphere3))
    (U : Set ↥sphere3), IsOpen U → ∀ (m : ∀ y, i y ∈ U)
    (r : C(↥U,Y)), (∀ y, r ⟨i y,m y⟩ = y) →
    ∀ x ∉ range i, (∀ y ∉ U, JoinedIn (range i)ᶜ x y) → Vanish Y

end
end Frontier.RudolphAvoid
