module

public import Frontier.RudolphPair5.Proofs
public import Frontier.RudolphHandles5Ranked.Proofs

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

namespace Frontier.RudolphHandles5Detect

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5
open Frontier.RudolphPair5 Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups
  Frontier.RudolphTowers

/-- Only one alternating evaluation needs to be nonzero. -/
def Sees {N : ℕ} {D : Forest N} (P : Handles D X) (k : Type) [Field k] : Prop :=
  ∃ u v : H1 k X, (∑ i, formAt P.g (P.rows k u) (P.rows k v) i) ≠ 0

abbrev Page_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X] [Field k],
    Thick (X × Circle) → ∀ a : C₂ X, boundary2 a = 0 →
    (∃ u v : closed k X, cup u v a ≠ 0) →
    ∀ z : closed k X, (∀ w, cup w z a = 0) → z ∈ exacts k X

abbrev Detect_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {X k : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X] [Field k] {P : Handles D X},
    Thick (X × Circle) → P.relation → Sees P k → Function.Injective (P.rows k)

end Frontier.RudolphHandles5Detect
end
