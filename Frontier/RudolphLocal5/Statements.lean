module

public import Frontier.RudolphPrism5.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphLocal5

open Set

def Thick (X : Type) [TopologicalSpace X] :=
  IsTopologicalManifoldWithBoundary 3 X ∧ manifoldBoundary 3 X = ∅

abbrev Zero_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    Thick X → ∀ μ : TwistedChains X ℤ 3, chainBoundary X ℤ 2 μ = 0 →
    (∀ x, IsRelNull ∅ {x} μ) → ∃ w, chainBoundary X ℤ 3 w = μ

abbrev Generator_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X], Thick X →
    ∀ μ : TwistedChains X ℤ 3, chainBoundary X ℤ 2 μ = 0 →
    ∀ x, ¬ IsRelNull ∅ {x} μ →
      IsLocalGenerator ∅ x (mapCoeffs (Int.castRingHom ℝ) 3 μ) ∧
      (∀ n : ℤ, n ≠ 0 → ¬ IsRelNull ∅ {x} (n • μ)) ∧
      ∀ y, Joined x y → ¬ IsRelNull ∅ {y} μ

end Frontier.RudolphLocal5
end
