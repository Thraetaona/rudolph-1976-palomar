module

public import Frontier.RudolphDual4Compact.Proofs
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Pullback
open Canon Set Topology Frontier.RudolphDual4Compact Frontier.RudolphDual4Gauge
noncomputable section

/-- Integral fundamental chain on the compact quotient. -/
def Class (M : Type) [TopologicalSpace M] : Prop :=
  ∃ μ : TwistedChains M ℤ 4, chainBoundary M ℤ 3 μ ∈ twistedWithin ℤ (manifoldBoundary 4 M) 3 ∧
    ∀ m, IsLocalGenerator (manifoldBoundary 4 M) m μ

/-- No normality or connectedness condition is imposed on this finite covering. -/
abbrev Lift_Stmt : Prop :=
  ∀ {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [CompactSpace Y] [T2Space Y]
    {q : C(Y,M)}, IsLocalHomeomorph q → IsTopologicalManifoldWithBoundary 4 M → Class M →
    IsTopologicalManifoldWithBoundary 4 Y ∧ manifoldBoundary 4 Y = q ⁻¹' manifoldBoundary 4 M ∧ Class Y

abbrev Quotient_Stmt : Prop :=
  ∀ {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    [CompactSpace Y] [T2Space Y] {p : C(X,Y)} {q : C(Y,M)} {t : ℤ → C(X,X)},
    Cyclic p t → IsLocalHomeomorph q → IsTopologicalManifoldWithBoundary 4 M → Class M →
    Oriented ((q.comp p) ⁻¹' manifoldBoundary 4 M) t

end
end Frontier.RudolphDual4Pullback
