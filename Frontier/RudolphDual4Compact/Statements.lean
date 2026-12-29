module

public import Frontier.RudolphDual4Period.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDual4Compact
open Canon Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphHeightBoundary
  Frontier.RudolphDual4Cover Frontier.RudolphDual4Cap Frontier.RudolphDual4Gauge
  Frontier.RudolphDual4Rank Frontier.RudolphCoverRank Frontier.RudolphPageDual
open scoped LaurentPolynomial
noncomputable section

/-- Existence of the compact quotient by the cyclic subgroup of the full
deck action, with the prescribed boundary preimage. -/
def Oriented {X : Type} [TopologicalSpace X] (A : Set X) (t : ℤ → C(X,X)) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y) (p : C(X,Y)),
    Cyclic p t ∧ IsTopologicalManifoldWithBoundary 4 Y ∧ p ⁻¹' manifoldBoundary 4 Y = A ∧
    ∃ μ : TwistedChains Y ℤ 4, chainBoundary Y ℤ 3 μ ∈ twistedWithin ℤ (manifoldBoundary 4 Y) 3 ∧
      ∀ y, IsLocalGenerator (manifoldBoundary 4 Y) y μ

abbrev Duality_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {t : ℤ → C(X,X)}, Oriented A t →
    ∀ (k : Type) [Field k], ∃ L, Caps k A t L

abbrev Sufficient_Stmt : Prop :=
  ∀ {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {x : X} {ρ : Travel x →+ G} {W : FiberBundleCore X X G}
    {l : G →+ ℤ} {h : W.TotalSpace → ℝ} {u : G}
    (le : A ⊆ K) (reg : Regular ρ W), l u = 1 → Both W l h →
    OnPair k W.proj K A → Oriented (inside W.proj K A) (turns reg K u) →
      Enough k (sub W.proj le)
end
end Frontier.RudolphDual4Compact
