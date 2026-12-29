module

public import Frontier.RudolphCocycles.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPairRank
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphFilled
  Frontier.RudolphTube Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
  Frontier.RudolphCocycles
noncomputable section

abbrev H2 (k : Type) [Field k] {X : Type} [TopologicalSpace X] (A : Set X) :=
  Homology (rel2 k A) (rel3 k A)

/-- No connectedness hypothesis on either space. -/
abbrev Relative_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (r : C(Y,X)), (∀ x, r (i x) = x) →
    Module.Finite k (H2 k (∅ : Set Y)) →
    Module.Finite k (H2 k (∅ : Set X)) ∧
      ∀ (A : Set X), Module.Finite k (H1 k ↥A) → Module.Finite k (H2 k A)

/-- For CutLaw on the actual compact exterior, it suffices to know
finite H₂ on the raw cover and finite H¹ on the entire lifted boundary. -/
abbrev Compact_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}, Tube d e r → 0 < a → a < r →
    ∀ {Y : Type} [TopologicalSpace Y] (p : Y → ↥(complement d)), IsCoveringMap p →
    ∀ (k : Type) [Field k], Module.Finite k (H2 k (∅ : Set Y)) →
      let D := p ⁻¹' K d e a
      Module.Finite k (H2 k (∅ : Set ↥D)) ∧
        (Module.Finite k (H1 k ↥(p ⁻¹' full d e a)) →
          Module.Finite k (H2 k {y : ↥D | p y.val ∈ full d e a}))

end
end Frontier.RudolphPairRank
