module

public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop
public import Frontier.RudolphCapCycle.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphConvert
open Canon Frontier.RudolphCircle Frontier.RudolphSingular Frontier.RudolphCapCycle
noncomputable section

/-- The integral comparison retains the actual chains, including all faces. -/
abbrev Conversion_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    ∃ (a : C₁ X ≃+ singularChains X 1) (b : C₂ X ≃+ singularChains X 2)
      (c : C₃ X ≃+ singularChains X 3),
      (∀ v, singularBoundary X 1 (b v) = a (boundary2 v)) ∧
      ∀ w, singularBoundary X 2 (c w) = b (boundary3 w)

def Bounds (X : Type) [TopologicalSpace X] : Prop :=
  ∀ c : singularChains X 2, singularBoundary X 1 c = 0 →
    ∃ b : singularChains X 3, singularBoundary X 2 b = c

abbrev Compare_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X], Vanish X ↔ Bounds X

end
end Frontier.RudolphConvert
