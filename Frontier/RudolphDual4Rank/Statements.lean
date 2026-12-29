module

public import Frontier.RudolphPageH1.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDual4Rank
open Frontier.RudolphPageH1
variable {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]

/-- Independent of the page, return map, fundamental class, chosen
four-chain, and orientation of the time coordinate. -/
def Enough (k : Type) [Field k] (j : C(B,X)) : Prop :=
  Module.finrank k (H1 k B) ≤ 2 * Module.finrank k (LinearMap.range (pull k j))

abbrev Lower_Stmt : Prop :=
  ∀ {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    (j : C(B,X)), Module.Finite k (H1 k B) →
  ∀ h : H1 k B →ₗ[k] Module.Dual k (H1 k B),
    (∀ w : Module.Dual k (H1 k B), (∀ v, w (pull k j v) = 0) →
      ∃ z, h (pull k j z) = w) → Enough k j

end Frontier.RudolphDual4Rank
